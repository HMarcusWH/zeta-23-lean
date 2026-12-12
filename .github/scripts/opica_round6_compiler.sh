#!/usr/bin/env bash
set -euo pipefail
pkg=research/RHRC/integration/opica_round6
GROUP=$1
out="$RUNNER_TEMP/round6-audit/$GROUP"
mkdir -p "$out"
git rev-parse HEAD 'HEAD^{tree}' > "$out/head-tree.txt"
python3 -B "$pkg/constraint_graph.py" --group "$GROUP" --build-imports > "$out/modules.txt"
mapfile -t modules < "$out/modules.txt"
test "${#modules[@]}" -gt 0
lake build "${modules[@]}"
if [[ "$GROUP" == round6 ]]; then
  lake env lean -DwarningAsError=true -j2 -s262144 Zeta23/OPICARound6/PrimeFactorPaths/Verify.lean | tee "$out/finite-statements.log"
  cp "$pkg/controls/NegativeTypes.lean.txt" "$out/NegativeTypes.lean"
  code=0
  lake env lean -DwarningAsError=true -j2 -s262144 "$out/NegativeTypes.lean" > "$out/negative-raw.log" 2>&1 || code=$?
  test "$code" -eq 1
  sed 's|^.*/NegativeTypes\.lean:|NegativeTypes.lean:|' "$out/negative-raw.log" > "$out/negative-types.log"
  diff -u "$pkg/controls/NegativeTypes.expected.txt" "$out/negative-types.log"
fi
python3 -B "$pkg/constraint_graph.py" --group "$GROUP" --audit-source "$out/CatalogAudit.lean"
lake env lean -DwarningAsError=true -j2 -s262144 "$out/CatalogAudit.lean" | tee "$out/catalog.log"
python3 -B "$pkg/constraint_graph.py" --group "$GROUP" --check-axioms "$out/catalog.log" > "$out/catalog-axioms.json"
