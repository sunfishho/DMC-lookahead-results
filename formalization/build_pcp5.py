#!/usr/bin/env python3
"""Replay the pinned Halava PCP(5) development using a compiled Mathlib."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile


ARCHIVE_SHA256 = "499854f5dde11a9ad8290523e3570aa8617b2705d851dfa616f0bc8c465ea038"
LEAN_VERSION = "4.36.0"
MATHLIB_REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PCP_PATCH = Path(__file__).resolve().with_name("pcp5-lean-4.36.patch")
TARGET = "Pcp5Lean.PCP5Unconditional"
LOCAL_IMPORT = re.compile(r"^import\s+(Pcp5Lean\.\w+)\s*$", re.MULTILINE)
AUDITED_THEOREMS = (
    "Pcp5Lean.PCP5Problem.solvable_not_computable",
    "Pcp5Lean.EndToEnd.source_halts_iff_pcp5",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_environment(cache_project, lean_arg):
    packages = cache_project / ".lake" / "packages"
    mathlib = packages / "mathlib"
    if not mathlib.is_dir():
        mathlib = cache_project
    revision = subprocess.check_output(
        ["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != MATHLIB_REVISION:
        raise SystemExit(f"Expected cached Mathlib {MATHLIB_REVISION}, found {revision}.")
    artifacts = mathlib / ".lake" / "build" / "lib" / "lean"
    paths = [artifacts, *sorted(packages.glob("*/.lake/build/lib/lean"))]
    for module in ("Mathlib/Tactic", "Mathlib/Computability/Halting"):
        if not (artifacts / f"{module}.olean").is_file():
            raise SystemExit(f"The existing cache is missing {module}.olean.")
    if lean_arg is None:
        elan = shutil.which("elan") or str(Path.home() / ".elan" / "bin" / "elan")
        lean = subprocess.check_output(
            [elan, "which", "lean"], cwd=cache_project, text=True
        ).strip()
    else:
        lean = str(lean_arg.resolve())
    actual_version = subprocess.check_output([lean, "--version"], text=True)
    if not actual_version.startswith(f"Lean (version {LEAN_VERSION},"):
        raise SystemExit(f"Expected Lean {LEAN_VERSION}, found {actual_version.strip()}.")
    return lean, list(dict.fromkeys(p for p in paths if p.is_dir()))


def prepare_source(archive, patch, workdir):
    if sha256(archive) != ARCHIVE_SHA256:
        raise SystemExit("The PCP(5) ZIP checksum differs from the pinned Zenodo archive.")
    # A new patch gets a new checkout and build cache.
    stage = workdir / f"port-{sha256(patch)[:16]}"
    source = stage / "lean-pcp5-main"
    marker = stage / "patched"
    if not marker.is_file():
        stage.mkdir(parents=True, exist_ok=True)
        with ZipFile(archive) as z:
            for name in z.namelist():
                path = Path(name)
                if path.parts[:1] != ("lean-pcp5-main",) or ".." in path.parts:
                    raise SystemExit(f"Unexpected path in PCP(5) archive: {name}")
            z.extractall(stage)
        subprocess.run(
            ["patch", "--batch", "-p1", "-i", str(patch)], cwd=source, check=True,
            stdout=sys.stderr
        )
        marker.touch()
    return source, stage / "lib"


def build_target(lean, search_paths, source, build, jobs):
    graph = {}

    def path(module, suffix, root):
        return root.joinpath(*module.split(".")).with_suffix(suffix)

    def register(module):
        if module not in graph:
            imports = LOCAL_IMPORT.findall(path(module, ".lean", source).read_text())
            graph[module] = imports
            for name in imports:
                register(name)

    def reusable(module):
        obj = path(module, ".olean", build)
        if not obj.is_file():
            return False
        timestamp = obj.stat().st_mtime
        return (
            path(module, ".lean", source).stat().st_mtime <= timestamp
            and all(path(dep, ".olean", build).stat().st_mtime <= timestamp
                    for dep in graph[module])
        )

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build] + search_paths))

    def compile_module(module):
        obj = path(module, ".olean", build)
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = obj.with_suffix(".log")
        # Publish an object file only after Lean exits successfully.
        pending = obj.with_suffix(".pending.olean")
        with log.open("wb") as stream:
            completed = subprocess.run(
                [lean, "-j", "1", "-DmaxHeartbeats=1600000",
                 "-o", str(pending), str(path(module, ".lean", source))],
                cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT
            )
        if completed.returncode != 0:
            print(log.read_text(), file=sys.stderr)
            return False
        pending.replace(obj)
        return True

    register(TARGET)
    done, failed = set(), set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while TARGET not in done:
            count = len(done)
            for module, imports in graph.items():
                if module in done or module in failed or module in running.values():
                    continue
                if not set(imports) <= done:
                    continue
                if reusable(module):
                    done.add(module)
                elif len(running) < jobs:
                    running[pool.submit(compile_module, module)] = module
            if not running:
                if len(done) == count:
                    break
                continue
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                if future.result():
                    done.add(module)
                    print(f"{len(done)}/{len(graph)} checked: {module}", file=sys.stderr)
                else:
                    failed.add(module)
    if TARGET not in done:
        raise SystemExit(f"PCP(5) replay failed: {', '.join(sorted(failed))}.")
    return env


def audit(lean, env, source):
    command = f"import {TARGET}\n" + "".join(
        f"#print axioms {theorem}\n" for theorem in AUDITED_THEOREMS
    )
    result = subprocess.run(
        [lean, "--stdin"], input=command, text=True, env=env, cwd=source,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True
    ).stdout
    print(result, file=sys.stderr, end="")
    for theorem in AUDITED_THEOREMS:
        match = re.search(
            rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", result
        )
        if match:
            axioms = {a.strip() for a in match[1].split(",") if a.strip()}
            if not axioms <= STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axioms in {theorem}: {axioms - STANDARD_AXIOMS}")
        elif f"'{theorem}' does not depend on any axioms" not in result:
            raise SystemExit(f"Missing axiom audit for {theorem}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True,
                        help="lean-pcp5-main.zip from Zenodo record 24778217")
    parser.add_argument("--mathlib-project", type=Path, required=True,
                        help="Lake project with the pinned Mathlib already compiled")
    parser.add_argument("--work-dir", type=Path, required=True,
                        help="directory for patched sources and generated Lean artifacts")
    parser.add_argument("--lean", type=Path, help="existing Lean executable")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean, paths = lean_environment(args.mathlib_project.resolve(), args.lean)
    source, build = prepare_source(
        args.archive.resolve(), PCP_PATCH, args.work_dir.resolve()
    )
    env = build_target(lean, paths, source, build, args.jobs)
    audit(lean, env, source)
    print(build)


if __name__ == "__main__":
    main()
