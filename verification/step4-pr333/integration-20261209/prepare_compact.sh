#!/usr/bin/env bash
# Preserve the historical preparation, then release only our temporary checkouts.
set -euo pipefail
stage=$1
out=$2
scratch=$3
test ! -e "$stage"
test ! -e "$out"
test ! -e "$scratch"
mkdir -p "$scratch"
repo=$(git rev-parse --show-toplevel)
RUNNER_TEMP="$scratch" bash verification/step4-pr333/qualify_s3_direct.sh prepare "$stage" "$out"
repair=verification/step4-pr333/r3-successor-source/apply_compact_sources.py
if test -f "$repair"; then
  python3 -B "$repair" --stage "$stage" --receipt "$out/s3-source.json"
fi
python3 - "$repo" "$scratch" <<'PY'
from pathlib import Path
import subprocess
import sys
repo, scratch = map(lambda x: Path(x).resolve(), sys.argv[1:])
raw = subprocess.check_output(['git', '-C', str(repo), 'worktree', 'list', '--porcelain'], text=True)
for line in raw.splitlines():
    if not line.startswith('worktree '):
        continue
    path = Path(line.removeprefix('worktree ')).resolve()
    if scratch in path.parents:
        subprocess.run(['git', '-C', str(repo), 'worktree', 'remove', '--force', str(path)], check=True)
PY
