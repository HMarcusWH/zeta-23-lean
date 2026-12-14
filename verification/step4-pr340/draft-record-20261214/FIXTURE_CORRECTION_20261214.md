# Reviewed ScalarDual fixture correction — 14 December 2026

This correction updates a proposed literal expectation and its digest bindings.
The original three PR340 Lean modules remain byte unchanged. The final repaired
predecessor and composition-policy pins remain zero; this preview is unsealed.

## Evidence and defect

The development run at `223223102ad647c4cf0034931b85f39ace1d6529` compiled all three
original modules and all three earlier fixture modules. Its exact-type consumer
failed for `ScalarDual.full_residual`; the other 48 roots reported individual
success markers. The complete development aggregate failed.

- [Failed job and raw diagnostic](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/49189465926/job/151320935876).
- Original source commit: `22f55b2e145b5b2c665d023a842163ef700ed67e`.
- Original `ScalarDual.lean` blob: `306d6e03e225b6ad71679849fa6493b32e84cf56`.
- Original source SHA-256: `897576ae09ea2ffc3c262fe8efcd467a7cca569e5aa6f1e50ba6f0c8cc3ba090`.
- Diagnostic artifact: `16710370026`, archive SHA-256
  `101a91998ce6a51f9ae2c3a9b460d17a3c9230b0cfc50d967686bb86e67e8873`.

The earlier header review missed two section instances retained by the compiled
original declaration. Its expectation quantified only `NormedAddCommGroup E`.
This correction inserts `[InnerProductSpace ℂ E] [CompleteSpace E]` immediately
after that binder in `E_full_residual`. Its remaining domains, binder order,
hypotheses and conclusion are unchanged. The fixture comment is corrected too.

## Exact transition

| Object | Earlier digest | Corrected digest |
| --- | --- | --- |
| ScalarDual fixture Git blob | `95a5bd334af79f855623f5f96acc6e29f5cf91c2` | `0a6fc761357a0f57ac458079a21a2939a6744bbc` |
| ScalarDual fixture SHA-256 | `5f7586d7c0b56b3c9aeda780364a0f668c6a12fc404350473c76b6e978cfaf8b` | `741b2cbe41d7e70155211d4cb4e8c6097896845657eab5203566c840bd7aa7be` |
| Catalog Git blob | `05b97781e25d62b338ff658bea78f5d1989f1844` | `82f4c089e69d929abd5dac933cada202e4254252` |
| Catalog SHA-256 | `22ba6433f5412e6231964e1c7166be56f2dcd763f382fa0ed593f8d7fbe9b2de` | `2599ce8564a3713efc16a50b7337cb64e1610bbb0332eaebfb3c81678da8440f` |

The other two literal fixture files, all original source bindings, all 49 roots,
the 13/19/17 partition, compiler and Mathlib pins, and the original 186-unit
contract boundary remain unchanged. The prior fixture and catalog remain in
Git history; qualification never regenerates expected propositions from a
candidate's type.

The development runner adds a literal negative challenge containing the former
omitted-instance expectation. It runs after compiling the original ScalarDual
module and must be rejected by the unchanged exact-type comparator. The five
original comparator controls stay present. The composition adapter separately
rejects a fixture with those instances removed at its frozen byte boundary.

## Validation and limits

The revised preview has 55 Python controls in each ordinary and optimized mode:
13 composition, 11 research scope, 14 aggregate, four dedicated workflow and 13
inherited-routing tests. The standalone development source preparation and four
local controls also pass in both modes. These results validate input binding and
rejection paths; they do not compile the corrected Lean expectation.

A fresh development run must compile all three original modules and all 49
exact-type/binder/axiom consumers, including the new omitted-instance rejection.
Complete combined dependency, repeat, alternate-kernel, canonical and finite
research qualification remains required. RH, C1 and the independent Step4 supply
remain OPEN. No mathematical claim or supplier is promoted by this correction.
