#!/usr/bin/env bash
# Route the composed source through the delivered proof, kernel and origin auditors.
set -euo pipefail
repo=$1
head=$2
stage=$3
source_receipt=$4
runtime_receipt=$5
out=$6
repeat=$7
here=verification/step4-pr333/r3-s3-followup-20261210
successor=verification/step4-pr333/r3-integration-20261210
common=(--repo "$repo" --head "$head" --stage "$stage")

python3 -B "$here/direct4_qualify.py" stock "${common[@]}" --out "$out/direct4" \
  --source-receipt "$source_receipt" --runtime-receipt "$runtime_receipt"
python3 -B "$here/direct4_qualify.py" closure "${common[@]}" --out "$out/direct4"
python3 -B "$here/origin87_qualify.py" run "${common[@]}" \
  --direct-out "$out/direct4" --out "$out/origin87"
python3 -B "$here/actual7_qualify.py" stock "${common[@]}" \
  --direct-out "$out/direct4" --out "$out/actual7"
python3 -B "$here/actual7_qualify.py" closure "${common[@]}" --out "$out/actual7"
for pair in direct4:s3-original-direct4 actual7:s3-actual-physical7; do
  for phase in fresh alternate; do
    python3 -B "$here/kernel_qualify.py" "$phase" "${common[@]}" --scope "${pair#*:}" \
      --evidence "$out/${pair%:*}" --out "$out/${pair%:*}-kernels"
  done
done
python3 -B "$successor/s3_successor_repeat.py" record "${common[@]}" --out "$out" --repeat "$repeat"
