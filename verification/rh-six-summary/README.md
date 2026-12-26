# Summary of the six RH endpoint checks

[`summarize.py`](summarize.py) turns the finished jobs of `rh-six-main.yml` into one result. It covers source `c60de92b` and needs all six routes. It checks existing evidence and compiles nothing.

For each route it requires:

- a successful GitHub job, in the named run and attempt, started from a reviewed harness commit
- an artifact that matches GitHub's digest and its own checksums
- the expected source, module, theorem and three standard axioms
- acceptance by Nanoda and Lean in both the receipt and the comparator log

## Run it

The [workflow](../../.github/workflows/rh-six-summary.yml) starts when `runs.json` is pushed to its branch. Add that file only after all six jobs have passed. Give each route its own run and attempt:

```json
{
  "strict": {"run_id": 51992487302, "attempt": 1},
  "compact_windows": {"run_id": 51992487302, "attempt": 1},
  "compact_displacement": {"run_id": 51992487302, "attempt": 1},
  "native_windows": {"run_id": 51992487302, "attempt": 1},
  "native_displacement": {"run_id": 51992487302, "attempt": 1},
  "tensor": {"run_id": 51993020157, "attempt": 1}
}
```

A replacement run from a new harness commit must be reviewed and added to `HARNESSES` first. A harness that splits a route into several jobs also needs changes to the job and evidence checks. The source artifacts expire after 90 days.

A green summary records **formal validation PASS** and **project admission PENDING**. RH, C1 and Step 4 remain open under manual admission.
