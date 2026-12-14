# R3 S3 actual-source import projection

## Result

The assigned source and the actual historical compact source recipe both close without a missing project source. The first dependency in all three actual fixture prerequisite orders is `Zeta23Arithmetic.Lib.General.LinearAlgebra.Base`, whose line 9 imports the entire `Mathlib` umbrella. The two existing local Mathlib source/cache roots inspected here contain `Mathlib.lean` but lack `Mathlib.olean`. This is a package availability barrier, not a newly observed Lean elaboration failure.

This audit ran no Lean or Lake command, rebuilt no cache, created no historical worktree, and emitted no historical full-stage PASS or receipt. Its script reconstructs source lookup in memory from immutable Git blobs. The graph is a **module import graph**; it is not the declaration type/value/structural/instance graph needed for proof acceptance.

The machine report is [narrow_cones.json](sandbox:/workspace/scratch/a579a155ea87/agent-blocks/narrow_cones.json), and the source-only reproduction is [reconstruct_narrow_cones.py](sandbox:/workspace/scratch/a579a155ea87/agent-blocks/reconstruct_narrow_cones.py).

## Exact scope and counts

All counts below exclude the generated literal fixture module itself and all external package modules. Fixture rows count their exact project prerequisites. Candidate rows include the named candidate module. Counts are for the existing source files and their complete import closures, not a proposed import reduction.

| Scope | Effective project modules | Retained Lib | Retained New | Arithmetic research | Arithmetic adapter | Native Zeta23 |
|---|---:|---:|---:|---:|---:|---:|
| Row-positive literal fixture F006 | 705 | 537 | 168 | 0 | 0 | 0 |
| Strong physical blocks literal fixture F007 | 719 | 537 | 173 | 9 | 0 | 0 |
| Registered s3-actual fixture union | 719 | 537 | 173 | 9 | 0 | 0 |
| Actual row-positive candidate | 709 | 537 | 168 | 4 | 0 | 0 |
| Actual strong blocks candidate | 764 | 537 | 173 | 54 | 0 | 0 |
| Registered s3-actual candidate/fixture union | 768 | 537 | 173 | 58 | 0 | 0 |
| Original direct-S3 literal fixture | 785 | 569 | 216 | 0 | 0 | 0 |
| Original direct-S3 Terminal/fixture union | **1185** | 573 | 219 | 109 | 1 | 283 |

The s3-actual union reaches the two registered actual candidates and the separately registered generic M47 frame-rank support module. That import relationship does not qualify the generic theorem or either actual candidate.

The prior R2 projection's 705 retained files and four research modules were reused as a historical reference, then checked against the assigned commit. The current row-positive cone reproduces its exact 709 modules and exact retained inventory. The strong fixture adds five retained modules to the row fixture: `New.Columns.LocalStatement`, `New.Columns.MarkedPrimeType`, `New.Endgame.ShortAndEnough`, `New.Rows.RowVolume`, and `New.Seesaw.SeesawTheorem`. Its nine definition/support modules account for the remainder of 719.

## Immutable source authentication

The projection remains bound to commit `9f62bf89b4e86adcdfea155c2322859bed000bdd`, tree `5065d9c3573765299fa37fc03ae72edc8f6b9a4d`.

The previous R2 source projection has SHA-256 `aae0385fb16b1d8db89f5c37c682b25cbc8c4d5b9eee6db16839503c1c29a3da`. Every one of its 705 retained source blobs still matches both its original record and the assigned commit. Across the complete union examined here, all 792 retained port modules were checked against `PORT_MANIFEST.json`, inverse import relocation, and `SOURCE_TREE_LOCK.json`. The frozen `ArithmeticOnly` cut was checked against its cut hash; it was not misrepresented as the full original Main source.

The port manifest remains Git blob `7ca689b1ce9b63df5b9256e1d47e426c05429a41`, identical at R7 and the assigned base. The supplier lock remains blob `4138d620093dd2a497c547d46caa97eed01a043d`, identifying `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, supplier tree `5eb1240f03e791edd3fc7aa84a3a7d8dc3997b7f`. Attribution and Apache-2.0 notices are preserved. These inverse-source checks do not substitute for the unchanged full-stage `port.verify_files` procedure or a proof check.

| Relevant source | Git blob | SHA-256 |
|---|---|---|
| Retained LinearAlgebra/Base.lean | `af2f813ce164db98a00572627a1dd1e38012b641` | `6a35cf7250f075d7fb1df15085a079934b15ddadfd7d9c4151b67e16062a1cf5` |
| M43ActualBlocks.lean | `b82b07aabe3967c9cb45dd84cb27614fe4e363ca` | `cac55521b2cf54f77bad49b8b8fa43965493bab8847f65a798507fd40b232275` |
| Row-positive literal fixture | `29b3b9b989f44c9b6dda263d21e59bbac5813e1f` | `6b4d5b9582f6fb16208f3a1ab4c2ad3a7010dc2ac3c48748e7b9e55b2777aafd` |
| Strong-blocks literal fixture | `24b80a207360f09e7d4a4fd153ca6f548a2aceb0` | `ae51fa2f4f74a51c27290797ad14d038cf0c8c778688b646e3423885015262ee` |
| Original direct-S3 literal fixture | `b50f23422c4d21886cc0376632056ef7d83be556` | `75226a3f80d28291b79c475eac5a9de5ed4a22e8511d7b787fdee35c76383924` |

The assigned-to-live comparison at `832323de1f765f7a8f703ef5ff3e74a9a7a162e9` contains exactly one changed Lean file, `S3/SourceMatch.lean`. Its assigned blob is `b59f1487277b258bc1f2b930e3423056c3ede86c`; the live commit tree identifies blob `a3e9a3409a29fd479a515f9165fd48e964227f3f`. The live proof body was not substituted into this assigned-base projection.

## Historical compact provenance changes the direct count

The reconstruction follows the unchanged source recipe: R7 archive and 20 exact compatibility replacements; strict additions and two exact replacements; eight compact additions; the native-frontier projection; V3's 12 exact replacements; then current assigned Step4 sources. It authenticates replacement preimages and outputs against immutable blobs. It also checks that the intervening R23 project changes outside the two Step4 source directories are empty.

The compact Lake configuration is reconstructed from the committed configuration literals and exact comparator additions: 2175 bytes, SHA-256 `8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272`. The pin is Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

All actual fixture and s3-actual source cones are byte-identical between assigned checkout source and the effective compact recipe. The original direct candidate cone differs in twelve effective native files: eleven R7 replacements and one strict replacement. Its raw assigned-checkout cone has 1186 modules, while the actual compact projection has **1185**. The R7 `ResidueCalcOnRectangles` replacement removes the import of `Zeta23.FromPNTPlus.Tactic.AdditiveCombination`, accounting for the difference.

The original direct cone intersects eleven R7 replacement paths, thirty strict addition/replacement paths, and eight native-frontier paths. It intersects none of the eight compact additions or twelve V3 replacement paths. The Round2 composition's separate `CountByIntegralChi` compatibility patch intersects none of these audited cones. The JSON preserves every effective source identity, exact graph, topological order, overlay intersection, and source difference.

## Smallest next actual check

The assignment's order remains s3-kernel-rank, then s3-actual, then original direct-S3. The commands below identify the next actual-source boundary once earlier required gates are satisfied; they do not authorize bypassing the blocked generic fixture.

The next actual-source prerequisite is the same for F006, F007, and the original direct fixture. Once a properly authenticated stage and full pinned package import environment are available, the existing qualifier's first project command is, from that stage:

```bash
lake env lean --tstack=400000 -DmaxHeartbeats=4000000 \
  -o "$STAGE/.lake/build/lib/lean/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.olean" \
  Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean
```

This is the actual retained source, not a replacement probe. Its unchanged line 9 needs `Mathlib.olean` and its full valid import closure. Read-only observations found no `Mathlib.olean` in either `/workspace/scratch/66d7253e91a0/minimal-stage/.lake/packages/mathlib` or `/workspace/scratch/ea6e8b13419d/mathlib`. This does not claim that a Lean invocation was attempted or that those roots are the only possible package locations.

After the 705 row-fixture project prerequisites have been freshly built, the smallest literal actual fixture command is the unchanged generated F006 command:

```bash
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' _ \
  "$OUT/objects" --tstack=400000 -DmaxHeartbeats=800000 \
  --root="$OUT/packet/source" \
  -o "$OUT/objects/R2Expected/F006.olean" \
  "$OUT/packet/source/R2Expected/F006.lean"
```

The registered combined s3-actual run builds the union of **719** fixture prerequisites before F006 and F007, then builds candidates and comparators. Its fixture-first boundary remains intact. No first actual-source diagnostic, literal type result, axiom result, declaration dependency cut, independent rebuild, repeat, alternate-kernel receipt, or supplier admission is supplied by this projection.
