#!/usr/bin/env bash
# Replay prior source guards at their authenticated historical checkouts.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
repo="$(git rev-parse --show-toplevel)"
out="$1"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
work="$(mktemp -d "${RUNNER_TEMP:-/tmp}/step4-historical.XXXXXXXX")"
prefix=verification/step4-pr333

run_both() {
  local name="$1"
  shift
  python3 -B "$@" > "$out/$name.log" 2>&1 || { cat "$out/$name.log"; return 1; }
  python3 -O -B "$@" > "$out/$name-optimized.log" 2>&1 || { cat "$out/$name-optimized.log"; return 1; }
}

e1=e6e1eee9736567a8a3b1c02de3c4c725a26f4a17
m27=df295b94c0fc1f56b8c609d5ff398499d0fde4a8
m29=6ff8b966d0d70eafafb96b50bb2279916cace267
m36=1fe579622a6616fcc021518f51f7c5eec6ea5286
m37=bc8d5226f006d2db2c2e05a22e48249dd59b2ba4
m39=c96129d922b43a20e2a7bc4d795bb03dc84347e3

git -C "$repo" worktree add --detach "$work/e1" "$e1"
(
  cd "$work/e1"
  run_both e1-source "$prefix/verify_contracts.py"
  run_both e1-controls "$prefix/controls.py"
  run_both e1-research-controls "$prefix/research_controls.py"
  run_both e1-native-sampling-controls "$prefix/native_sampling_controls.py"
  run_both e1-reconciler "$prefix/reconcile.py" --self-test
  run_both e1-continuation-controls "$prefix/continuation_controls.py"
)
git -C "$repo" worktree remove "$work/e1"

git -C "$repo" worktree add --detach "$work/m27" "$m27"
(
  cd "$work/m27"
  run_both m27-source "$prefix/verify_contracts.py"
  run_both m27-controls "$prefix/test_intake_gate.py"
  python3 -B "$prefix/intake_controls.py" > "$out/m27-intake-finite.log" 2>&1 ||
    { cat "$out/m27-intake-finite.log"; exit 1; }
)
git -C "$repo" worktree remove "$work/m27"

git -C "$repo" worktree add --detach "$work/m29" "$m29"
(
  cd "$work/m29"
  run_both m29-source "$prefix/verify_contracts.py"
  run_both m29-controls "$prefix/test_intake_gate.py"
)
git -C "$repo" worktree remove "$work/m29"

for batch in m36 m37 m39; do
  pin="${!batch}"
  git -C "$repo" worktree add --detach "$work/$batch" "$pin"
  (
    cd "$work/$batch"
    run_both "$batch-source" "$prefix/verify_$batch.py"
    run_both "$batch-controls" "$prefix/test_$batch.py"
  )
  git -C "$repo" worktree remove "$work/$batch"
done
rmdir "$work"
