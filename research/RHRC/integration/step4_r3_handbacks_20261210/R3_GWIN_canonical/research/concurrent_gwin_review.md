# Concurrent GWIN source correspondence review

**Conclusion:** the published three-root implementation and this worker's four-root implementation deliver the same progression prime-power ingredient. They are alternate source realizations of one mathematical contribution. Do not count seven independent results, change the original 186-unit denominator, or discharge any of the seven original GWIN units on this basis.

This was a read-only source comparison. No source, frozen expectation, ref, or registry was changed; no publication was attempted. No compiler, closure, repeat, independent dependency rebuild, or alternate-checker result is established by this note.

## Source identities

| Variant | Exact head | Candidate module | Candidate Git blob | Candidate SHA-256 |
|---|---|---|---|---|
| This worker | `95054745f3f510d528bde777fab0f15ddb7103bc` | `Zeta23.Step4Compression.Analytic.GWIN.ResidueClassPrimePower` | `04ed23bba4941b7521b8eb62fcc6b3a91b0bb834` | `50e252bd31e1079a6ae70ce3d5fe04e191f1f5e09d75b9ef0aabeb090b45d8dd` |
| Concurrent publication | `bd979d45d5fa19747ee43ecaf3194d845619a4f5` | `Zeta23.Step4Compression.Analytic.GWIN.PrimePowerProgressions` | `411f6852b214a432a70ddcfa6daccc79798525ac` | `cbae5683e2f0928ec452fac0eec4840283543e7943bb41884d225a44e9033468` |

Both derive from assigned base `9f62bf89b4e86adcdfea155c2322859bed000bdd`. The concurrent source and its three literal expectations were fetched independently from the exact published head through GitHub. Copies are in `work/concurrent_remote/`; `concurrent_gwin_review.json` records exact bytes, SHA-256 and Git blobs.

## Mathematical and type correspondence

All names in the table are in namespace `Zeta23.Step4Compression.Analytic.GWIN`.

| This worker | Concurrent publication | Relationship |
|---|---|---|
| `residuePsi` | `progressionPsi` | Same finite von Mangoldt sum over `Finset.Icc 1 (Nat.floor x)` after unfolding. |
| `residueTheta` | `progressionTheta` | Same prime-only sum. Ours tests `Prime n ∧ residue`; concurrent tests `residue ∧ Prime n`. Equality needs conjunction commutation, rather than raw literal identity. |
| `residue_psi_sub_theta_eq_sum_nonprime` | `progression_primePower_gap_eq` | Same correction identity, for all q,a,x; the nonprime indicator conjunction also reverses order. |
| `residue_psi_sub_theta_nonneg` and `residue_psi_sub_theta_le` | `progression_primePower_gap_bounds` | Ours separates nonnegativity (all real x) and the upper bound (x≥1); concurrent combines both under x≥1. On the bound domain, conclusions coincide. |
| `residue_prime_power_absorption` | `progression_primePower_gap_vk` | Same exact VK expression and binder order: c>0, then eventually x, then every q and a. The threshold is uniform in q,a. |

Neither variant assumes positivity of q, reduced a, APVK, prime-only PNT, Family003, RH, or GRH for this correction. Both use the same Chebyshev bound and the same existing R2 `fixed_power_log_absorption` at C=2, beta=1/2, B=1.

The broader all-x nonnegativity root is a useful API split, but not a second arithmetic contribution: the concurrent identity already expresses a sum of nonnegative terms for all x. For x<1, both actual finite sums vanish. No new analytic estimate is present in that domain difference.

This is a mathematical/source-level correspondence. The statements are not interchangeable under a rigid literal/universe/binder gate without preserving each variant's own fixture or proving an explicit adapter. No Lean equivalence check between the variants was run here.

## Proposed identifier collision

Both proposals use R3-08 identifiers, with incompatible assignments:

| Proposed ID | This worker's proposal | Concurrent proposal |
|---|---|---|
| `R3-08.01` | Correction identity | Correction identity |
| `R3-08.02` | Nonnegativity only | Nonnegativity and upper bound |
| `R3-08.03` | Upper bound only | VK absorption |
| `R3-08.04` | VK absorption | Absent |

Central must key evidence by immutable source head, fully qualified root, fixture blob, and scope. It must not join these maps by short R3-08 ID or overwrite either fixture. These are supplemental proposals, not new frozen units. The modules use different fully qualified declarations, so both might coexist syntactically; that does not make their mathematics additive.

## Fixture and qualification provenance

This worker's fixture is `ResidueClassPrimePowerExpected.lean`, namespace `R3GWINExpected`, blob `22eae713e66e721cbe6cfb177941352a1ddd1fb7`, SHA-256 `eb33b3ecffe1985381ec86f2dacfeee4eb28e49a112c4b47f57cbcc06e4cabba`. Local git history preserves fixture commit `82c516d17d5cb4c5f27787761d86d1ab9b8d7c35` before candidate `95054745f3f510d528bde777fab0f15ddb7103bc`.

The concurrent fixture is `PrimePowerExpected.lean`, namespace `R3PrimePowerExpected`, blob `8ee545c6f8f0836a51163deab58210e9aa5016a4`, SHA-256 `a5beeb465376873c84828ad7aa46109b6b0d6289a30b73409f313cb9b4bcc7c7`, 2,101 bytes. Its published provenance says `NOT_COMPILED` and proof acceptance false. Its publication message separately claims a local checked source `7e376f7e334b10fb12cf159e96b9a23bd8af9fb6` and earlier fixture `a2e7b4014ce77954071eeb564199c851e6e34153`. Those are donor claims, not independently verified checks in this review. The published commit has the assigned base as its direct parent and adds candidate plus fixture together; that publication ancestry does not reproduce the claimed earlier fixture chronology.

The concurrent provenance's author string, `apvk_literature subagent`, is preserved as supplied metadata. This review does not authenticate that author identity or equate it with the present review agent.

Both fixtures expand the arithmetic sums and omit candidate imports. The concurrent fixture additionally imports `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics` and marks its proposition definitions `@[expose]`; this worker's fixture has four definitions without that additional direct import. Qualification receipts must remain bound to their actual fixture bytes and dependency cones.

## Safe central handling

Select one implementation and its exact expected types for composition. Keep the other as an alternate derivation/review artifact, or retain explicitly named adapters if existing consumers require both APIs. Any composed source needs its own normal qualification; checks cannot transfer merely from semantic equivalence, shared ancestry, author prose, or matched source import lists.

The shared remaining mathematical obligation is the deep prime-only AP estimate (or another actual APVK proof). Both variants only remove the higher-prime-power conversion step. Family003 qualification and full-range S1/S2 obligations remain separate. `proof_acceptance=false`; `independent_supplier_admitted=false`.

## Read-only evidence sources

- https://github.com/HMarcusWH/zeta-23-lean/commit/bd979d45d5fa19747ee43ecaf3194d845619a4f5
- https://github.com/HMarcusWH/zeta-23-lean/blob/bd979d45d5fa19747ee43ecaf3194d845619a4f5/Zeta23/Step4Compression/Analytic/GWIN/PrimePowerProgressions.lean
- https://github.com/HMarcusWH/zeta-23-lean/blob/bd979d45d5fa19747ee43ecaf3194d845619a4f5/verification/step4-pr333/r3-gwin-20261210/PrimePowerExpected.lean
- https://github.com/HMarcusWH/zeta-23-lean/blob/bd979d45d5fa19747ee43ecaf3194d845619a4f5/verification/step4-pr333/r3-gwin-20261210/PROPOSED_SUPPLEMENTAL_ROOTS.json
- https://github.com/HMarcusWH/zeta-23-lean/blob/bd979d45d5fa19747ee43ecaf3194d845619a4f5/verification/step4-pr333/r3-gwin-20261210/fixture_provenance.json
