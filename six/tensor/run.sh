#!/usr/bin/env bash
# Run on a clean Linux Actions worker with Python >= 3.11 and elan installed.
set -euo pipefail
[ "$#" = 2 ] || { echo "usage: $0 SOURCE_CHECKOUT FRESH_OUTPUT" >&2; exit 2; }
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(realpath "$1")"
out="$(realpath -m "$2")"
mkdir -p "$(dirname "$out")"
mkdir "$out"
work="$(mktemp -d "${RUNNER_TEMP:-/tmp}/tensor.XXXXXXXX")"
cd "$work"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
export LAKE_ARTIFACT_CACHE=false
src_tc='leanprover/lean4:v4.34.1'
judge_tc='leanprover/lean4:v4.36.0'
test "$(git -C "$repo" rev-parse HEAD)" = c60de92bdcee566dcf9436fc26fecb2dc8ed09ad
test "$(git -C "$repo" rev-parse 'HEAD^{tree}')" = b85e60d623a9e3172e33091a1738de678e2677da
git -C "$repo" diff --exit-code HEAD --stat
test "$(cat "$repo/research/S5Transfer/lean-toolchain")" = "$src_tc"
elan toolchain install "$src_tc"
elan toolchain install "$judge_tc"
src="$(elan run "$src_tc" lean --print-prefix)"
judge="$(elan run "$judge_tc" lean --print-prefix)"
for tool in lean lake nanoda_bin leanchecker-paranoid; do test -x "$judge/bin/$tool"; done
export ELAN_TOOLCHAIN="$src_tc" PATH="$src/bin:$PATH"
git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/lean4export.git exporter
test "$(git -C exporter rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
cp "$repo/research/S5Transfer/lean-toolchain" exporter/lean-toolchain
(cd exporter && "$src/bin/lake" build lean4export) 2>&1 | tee "$out/exporter-build.log"
check=(python3 -I -B "$here/verify.py" "$repo" "$out" "$src" "$judge" "$work")
"${check[@]}" controls
ml=d13f23b723b8a846827a245b89c10fc7d3f11612
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin "$ml"
git -C mathlib checkout -q --detach "$ml"
test "$(git -C mathlib rev-parse HEAD)" = "$ml"
(cd mathlib && "$src/bin/lake" exe cache get) >"$out/mathlib.log" 2>&1 || { tail -c 5000 "$out/mathlib.log"; exit 1; }
df -h .
collect() {
  if [ -f build/modules.jsonl ]; then cp build/modules.jsonl "$out/"; fi
  if [ -f build/success.json ]; then cp build/success.json "$out/"; fi
  if [ -d build/logs ]; then cp -r build/logs "$out/"; fi
}
trap collect EXIT
python3 -I -B "$repo/research/S5Transfer/build.py" tensor --lean-home "$src" \
  --mathlib "$work/mathlib" --out "$work/build" --jobs "${TENSOR_JOBS:-3}" 2>&1 | tee "$out/build.log"
git -C "$repo" diff --exit-code HEAD --stat
"${check[@]}" tensor
