#!/usr/bin/env bash
# Sourced on the exact child before switching to the historical parent.
set -euo pipefail
test "$(git rev-parse HEAD)" = "${round4_child_head:?}"
test "$(git rev-parse 'HEAD^{tree}')" = "${round4_child_tree:?}"
test -z "$(git status --porcelain --untracked-files=all)"
python -B -m research.RHRC.integration.opica_composition.cli inspect --repo . --output "$1"
test -s "$1"
test "$(git rev-parse HEAD)" = "$round4_child_head"
test "$(git rev-parse 'HEAD^{tree}')" = "$round4_child_tree"
