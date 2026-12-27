#!/usr/bin/env bash
# Judge a completed source build on the same hosted worker.
set -euo pipefail
repo="$(git rev-parse --show-toplevel)"
test "$(git -C "$repo" rev-parse HEAD)" = "${GITHUB_SHA:?}"
test "$(git -C "$repo" rev-parse 'HEAD^{tree}')" = "${SOURCE_TREE:?}"
test -z "$(git -C "$repo" status --porcelain)"
cd "${RUNNER_TEMP:?}"
test -s build/finish-compiled.json
mkdir checks
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
export LAKE_ARTIFACT_CACHE=false
src_tc='leanprover/lean4:v4.34.1'
judge_tc='leanprover/lean4:v4.36.0'
elan toolchain install "$judge_tc"
src="$(elan run "$src_tc" lean --print-prefix)"
judge="$(elan run "$judge_tc" lean --print-prefix)"
test "$src" = "$PREFIX"
for tool in lean lake nanoda_bin leanchecker-paranoid; do test -x "$judge/bin/$tool"; done
export ELAN_TOOLCHAIN="$src_tc" PATH="$src/bin:$PATH"
git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/lean4export.git exporter
test "$(git -C exporter rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
cp "$repo/research/S5Transfer/lean-toolchain" exporter/lean-toolchain
(cd exporter && "$src/bin/lake" build lean4export) 2>&1 | tee checks/exporter-build.log
check=(python3 -I -B "$repo/research/NativeTensorStep4/verify.py" "$repo" "$PWD/checks" "$src" "$judge" "$PWD")
"${check[@]}" controls
"${check[@]}" native
test -s checks/receipt.json
test -z "$(git -C "$repo" status --porcelain)"
