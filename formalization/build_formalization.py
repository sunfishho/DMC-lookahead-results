#!/usr/bin/env python3
"""Check the local Lean proof against an existing Mathlib build."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import build_pcp5


SOURCE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([\w.]+)",
                    re.MULTILINE)


def module_path(root, module, suffix):
    return root.joinpath(*module.split(".")).with_suffix(suffix)


def build_path(work, pcp_build):
    if pcp_build is None:
        return work / "lib"
    # Separate artifacts compiled against different versions of the replayed
    # dependency, even if the supplied artifact paths are reused.
    manifest = pcp_build / "Pcp5Lean" / "PCP5Unconditional.olean"
    if not manifest.is_file():
        raise SystemExit(f"Missing checked PCP(5) target: {manifest}")
    key = hashlib.sha256(f"{pcp_build}:{build_pcp5.sha256(manifest)}".encode()).hexdigest()
    return work / f"lib-{key[:16]}"


def local_graph(targets):
    graph = {}
    requires_pcp = False

    def register(module):
        nonlocal requires_pcp
        if module in graph:
            return
        imports = IMPORT.findall(module_path(SOURCE, module, ".lean").read_text())
        requires_pcp |= any(dep.startswith("Pcp5Lean.") for dep in imports)
        direct = [dep for dep in imports if module_path(SOURCE, dep, ".lean").is_file()]
        graph[module] = direct
        for dep in direct:
            register(dep)

    for module in targets:
        register(module)
    return graph, requires_pcp


def check_modules(lean, env, build, graph, jobs):
    def check(module):
        obj = module_path(build, module, ".olean")
        src = module_path(SOURCE, module, ".lean")
        inputs = [src] + [module_path(build, dep, ".olean") for dep in graph[module]]
        if obj.is_file() and all(p.stat().st_mtime_ns <= obj.stat().st_mtime_ns for p in inputs):
            return False
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = obj.with_suffix(".log")
        pending = obj.with_suffix(".pending.olean")
        with log.open("wb") as output:
            result = subprocess.run(
                [lean, "-j", "1", "-o", str(pending), str(src)],
                cwd=SOURCE, env=env, stdout=output, stderr=subprocess.STDOUT
            )
        if result.returncode != 0:
            raise SystemExit(f"Lean failed in {module}:\n{log.read_text()}")
        pending.replace(obj)
        return True

    done, ready = set(), set(graph)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while ready or running:
            for module in sorted(ready):
                if len(running) == jobs:
                    break
                if set(graph[module]) <= done:
                    ready.remove(module)
                    running[pool.submit(check, module)] = module
            if not running:
                raise SystemExit(f"Import dependency cycle: {', '.join(sorted(ready))}.")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                if future.result():
                    print(f"Checked {module}", file=sys.stderr)
                done.add(module)


def audit(lean, env, targets, theorems):
    if not theorems:
        return
    cmd = "".join(f"import {target}\n" for target in targets)
    cmd += "".join(f"#print axioms {theorem}\n" for theorem in theorems)
    result = subprocess.run([lean, "--stdin"], cwd=SOURCE, env=env, input=cmd,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, file=sys.stderr, end="")
    if result.returncode != 0:
        raise SystemExit("Lean could not audit the requested theorems.")
    for theorem in theorems:
        match = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]",
                          result.stdout)
        if match:
            axioms = {s.strip() for s in match[1].split(",") if s.strip()}
            extra = axioms - build_pcp5.STANDARD_AXIOMS
            if extra:
                raise SystemExit(f"Unexpected axioms in {theorem}: {extra}")
        elif f"'{theorem}' does not depend on any axioms" not in result.stdout:
            raise SystemExit(f"Missing axiom audit for {theorem}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--lean", type=Path, help="existing Lean executable")
    parser.add_argument("--print-lean-path", action="store_true",
                        help="print the complete Lean search path instead of the local object directory")
    pcp = parser.add_mutually_exclusive_group()
    pcp.add_argument("--archive", type=Path, help="pinned PCP(5) ZIP from Zenodo")
    pcp.add_argument("--pcp5-build", type=Path, help="previously checked PCP(5) library path")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--target", action="append", help="local module to build (repeatable)")
    parser.add_argument("--audit", action="append", default=[], help="theorem to audit (repeatable)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    targets = args.target or ["RoteTheorem"]
    lean, cache_paths = build_pcp5.lean_environment(args.mathlib_project.resolve(), args.lean)
    graph, requires_pcp = local_graph(targets)
    work = args.work_dir.resolve() / f"lean-{build_pcp5.LEAN_VERSION}"
    pcp_build = None
    if requires_pcp:
        if args.pcp5_build:
            pcp_build = args.pcp5_build.resolve()
        elif args.archive:
            pcp_source, pcp_build = build_pcp5.prepare_source(
                args.archive.resolve(), build_pcp5.PCP_PATCH, work / "pcp5"
            )
            pcp_env = build_pcp5.build_target(
                lean, cache_paths, pcp_source, pcp_build, args.jobs
            )
            build_pcp5.audit(lean, pcp_env, pcp_source)
        else:
            parser.error("a PCP(5) dependency requires --archive or --pcp5-build")
    build = build_path(work, pcp_build)
    search = [build] + ([pcp_build] if pcp_build is not None else [])
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search + cache_paths))
    check_modules(lean, env, build, graph, args.jobs)
    theorems = args.audit
    if not theorems:
        if "FeedbackGainTheorem" in targets:
            theorems = ["Rote.undecidable_PFA18", "FeedbackGain.undecidable_operational_feedback_gain"]
        elif "RoteWeakTheorem" in targets:
            theorems = ["Rote.undecidable_PFA18", "Rote.undecidable_PFA18_weak",
                        "Rote.undecidable_PFA18_any_word", "Rote.undecidable_PFA18_weak_any_word"]
        elif "RoteTheorem" in targets:
            theorems = ["Rote.undecidable_PFA18"]
        if "ZSCapacities" in targets:
            config = json.loads((SOURCE / "comparator" / "zs.json").read_text())
            theorems = [*theorems, *config["theorem_names"]]
    audit(lean, env, targets, theorems)
    print(env["LEAN_PATH"] if args.print_lean_path else build)


if __name__ == "__main__":
    main()
