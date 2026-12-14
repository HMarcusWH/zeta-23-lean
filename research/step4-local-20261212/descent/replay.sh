#!/usr/bin/env bash
# Run from a checkout or extraction with the earlier dual/ directory beside descent/.
set -euo pipefail
E=$(cd "$1" && pwd -P)
cd "$(dirname "$0")"
D=$(mktemp -d)
trap 'rm -rf -- "$D"' EXIT
test "$(git -C "$E" rev-parse HEAD)" = bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884
git -C "$E" diff --quiet HEAD
python3 -IB xi/replay.py > "$D/xi.txt"
cmp xi/replay.txt "$D/xi.txt"
echo "Direct and reflected coefficient tables agree"
python3 -IB filter/test.py "$E" "$D/filter" > "$D/filter.txt"
cmp filter/results.txt "$D/filter.txt"
cmp filter/records/intervals.json "$D/filter/intervals.json"
if test -d filter/records/fixed; then diff -qr filter/records "$D/filter"; fi
cat "$D/filter.txt"
python3 -B scattering/checks.py "$E" > "$D/scatter.txt"
cmp scattering/checks.txt "$D/scatter.txt"
cat "$D/scatter.txt"
python3 -IB moments/moments.py "$E" "$D/moments" > "$D/moments.txt"
cmp moments/moments.txt "$D/moments.txt"
if test -d moments/trials; then diff -qr moments/trials "$D/moments"; fi
tail -3 "$D/moments.txt"
python3 -IB multi/replay.py "$E" "$D/multi" > "$D/multi.txt"
cmp multi/results.txt "$D/multi.txt"
for p in bounds.json summary.json; do cmp "multi/records/$p" "$D/multi/$p"; done
if test -d multi/records/0; then diff -qr multi/records "$D/multi"; fi
cat "$D/multi.txt"
if test "$2" = "--with-rust"; then
  export CARGO_TARGET_DIR="$D/target"
  cargo build --locked --offline --manifest-path "$E/companions/proof-verifier/Cargo.toml" --bin encabulator-proof-verifier -j2
  python3 -IB native.py "$E" "$D/filter" "$D/moments" "$D/multi" "$D/target/debug/encabulator-proof-verifier" "$D/rust" > "$D/native.txt"
  cmp native.txt "$D/native.txt"
  if test -d native-receipts; then diff -qr native-receipts "$D/rust"; fi
  cat "$D/native.txt"
elif test "$2" != "--portable"; then
  echo "Choose --portable or --with-rust" >&2
  exit 2
fi
python3 -IB average/interpolate.py ../dual/contour > "$D/record.json"
cmp average/record.json "$D/record.json"
echo "All ten L=100 intervals match"
echo "PASS" "$2"
