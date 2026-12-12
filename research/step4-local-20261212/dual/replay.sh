#!/usr/bin/env bash
# Run with bash from a fresh extraction. All generated files go in a temporary directory.
set -euo pipefail
E=$(cd "$1" && pwd -P)
cd "$(dirname "$0")"
D=$(mktemp -d)
trap 'rm -rf -- "$D"' EXIT
test "$(git -C "$E" rev-parse HEAD)" = bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884
git -C "$E" diff --quiet HEAD
case "$2" in
  --full)
    python3 -IB contour/sample.py all > "$D/samples.txt"
    cmp contour/samples.txt "$D/samples.txt"
    ;;
  --quick)
    python3 -IB contour/sample.py 49/4 > "$D/calibration.txt"
    head -1 contour/samples.txt | cmp - "$D/calibration.txt"
    cp contour/samples.txt "$D/samples.txt"
    ;;
  *) echo 'Choose --quick or --full' >&2; exit 2 ;;
esac
echo 'Contour inputs checked' "$2"
python3 -IB source/source.py "$E" > "$D/source.txt"
cmp source/source.txt "$D/source.txt"
python3 -B cone.py "$E" "$D/cone"
python3 -IB audit/check_quartets.py | cmp - audit/checked.txt
python3 -B mesh/run.py "$E" "$D/mesh"
for p in summary.json hidden.json results.csv; do
  cmp "mesh/records/$p" "$D/mesh/$p"
done
if test -d mesh/records/lp; then diff -qr mesh/records "$D/mesh"; fi
python3 -IB contour/upper.py "$E" "$D/samples.txt" "$D/source.txt" "$D/score" > "$D/upper.txt"
cmp contour/upper.txt "$D/upper.txt"
if test -d contour/records; then diff -qr contour/records "$D/score"; fi
cat "$D/upper.txt"
echo 'PASS finite replay' "$2"
