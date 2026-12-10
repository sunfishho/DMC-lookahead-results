#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && $2 != --inadvisably-no-sandbox ) ]]; then
  echo 'Usage: verify.sh WORK_DIR [--inadvisably-no-sandbox]' >&2
  exit 2
fi
: "${LEAN_PATH:?Set LEAN_PATH to the compiled formalization and its dependencies}"

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
config=${COMPARATOR_CONFIG:-"$here/comparator.json"}
source_dir=$(cd -- "$(dirname -- "$config")" && pwd)
lean_bin=$("${LEAN:-lean}" --print-prefix)/bin
lean_version=$("$lean_bin/lean" --version)
if [[ $lean_version != 'Lean (version 4.36.0,'* ]]; then
  printf 'Expected Lean 4.36.0 but found %s\n' "$lean_version" >&2
  exit 2
fi
if [[ $(uname -s) != Linux && $# -ne 2 ]]; then
  echo 'Comparator uses a Linux sandbox. For trusted local exports, pass --inadvisably-no-sandbox explicitly.' >&2
  exit 2
fi

mkdir -p -- "$1"
work=$(mktemp -d "$(cd -- "$1" && pwd)/replay.XXXXXX")
printf 'Replay artifacts: %s\n' "$work"
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$work:$LEAN_PATH"

manifest=$(python3 - "$config" "$work/comparator.json" "${NANODA:-nanoda_bin}" <<'PY'
import json
from pathlib import Path
import shutil
import sys

config_path, runtime_path, nanoda = sys.argv[1:]
config = json.loads(Path(config_path).read_text())
nanoda_path = shutil.which(nanoda)
if nanoda_path is None:
    sys.exit("Set NANODA to the path of a nanoda_bin executable (0.4.32 was used for verification).")
config["external_kernels"]["nanoda"] = [str(Path(nanoda_path).absolute())]
Path(runtime_path).write_text(json.dumps(config, indent=2) + "\n")
print(config["challenge_module"], config["solution_module"], *config["theorem_names"], sep="\n")
PY
)
theorems=()
{
  IFS= read -r challenge_module
  IFS= read -r solution_module
  while IFS= read -r theorem; do
    theorems+=("$theorem")
  done
} <<< "$manifest"
challenge_path=${challenge_module//./\/}

# Comparator compares these kernel primitives as well as the requested theorems.
roots=("${theorems[@]}" propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)

printf '%s\n' "$lean_version"
mkdir -p -- "$(dirname -- "$work/$challenge_path.olean")"
"$lean_bin/lean" --root="$source_dir" -o "$work/$challenge_path.olean" "$source_dir/$challenge_path.lean"
"$lean_bin/leanexport" "$challenge_module" -- "${roots[@]}" > "$work/challenge.ndjson"
"$lean_bin/leanexport" "$solution_module" -- "${roots[@]}" > "$work/solution.ndjson"

comparator_args=(--config "$work/comparator.json"
  --challenge-from-export "$work/challenge.ndjson" --solution-from-export "$work/solution.ndjson")
if [[ $# -eq 2 ]]; then
  comparator_args+=("$2")
fi
"$lean_bin/lake" comparator "${comparator_args[@]}"
