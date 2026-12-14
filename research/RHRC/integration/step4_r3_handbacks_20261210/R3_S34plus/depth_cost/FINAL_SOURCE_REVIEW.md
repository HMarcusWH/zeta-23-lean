# R3-03 final source review

**Date:** 10 December 2026  
**Assigned baseline:** `9f62bf89b4e86adcdfea155c2322859bed000bdd`  
**Review scope:** source semantics, literal fixtures, proposal metadata and byte identities.  
**Outcome:** no mathematical or source-contract mismatch found by this review.  
**Qualification:** all eight proposed roots remain `CANDIDATE_UNCOMPILED`.

The reviewer authored `SelectedTestedRowPrice.lean` and cross-reviewed the other
two modules and their composition. No Lean process or build was run for this
final review. This memo is not an independent kernel, exact-type, axiom,
dependency-closure, repeat or alternate-checker receipt.

## Reviewed source identities

| Source under `Zeta23Arithmetic/Research/Step4Compression/S34Plus/` | SHA-256 |
|---|---|
| `TwoTierSelection.lean` | `7cc7eeb97807ab89778c17623bb8d190920df3e82e91afebb3edd8c2a3037fec` |
| `SelectedTestedRowPrice.lean` | `757aad0bf0336627ce5767b1c3241d6f2394dd41d86dae0b74813823ce553c32` |
| `CostedSelection.lean` | `f34bc05b80663e6e40b0c47fa235a03f06c535b3c8f8d9c5b4c0c8772c4cba25` |

The source, closed-fixture and pre-body-fixture SHA-256 and Git blob identities
in `PROPOSED_ROOTS.json` were recomputed from the reviewed bytes. All match.
The proposal has eight distinct root records, all with
`status=CANDIDATE_UNCOMPILED`, `proof_acceptance=false`, and an empty
`original_unit_discharge` list. Global acceptance and admission are false.

## Mathematical and quantifier findings

1. **Valid finite selection.** A basis of the designated subset F is extended
   inside E. The resulting full basis has exactly rank(F) elements in F, and
   the other rank(E)-rank(F) elements receive the H bound. This establishes
   the stated two-tier cost inequality. Neither a matroid-exchange axiom nor
   an extra premise `tau <= H` is needed for the implemented full-rank theorem.

2. **One actual carrier.** The actual prefix construction returns the same q
   and t explicitly. Every selected row belongs to E and hence to the original
   scaled projected image of integral ramified columns. The scale law remains
   quantified over every prime. No arbitrary low-cost linear combinations are
   substituted for original short generators.

3. **Original coverage and ordinary norm.** The selected size equals the rank
   of E. The original near-spanning inequality remains relative to
   `D.rowDim`. The all-embedding row norm bound yields the sharp covolume
   exponent containing `-2*n*log P.d`; the weaker record field is obtained
   separately. The implementation is a full-basis sufficient criterion, not
   the optimum over all rank-truncated near-spanning families.

4. **Prices precede local choices.** The exponent function is global on the
   candidate rows before every p-adic place and multifold twist. The actual
   selected family is chosen once from the combined row cost. The row-depth
   minimum is over natural prime powers that work simultaneously at all
   required places and twists. It is not the least arbitrary matrix-index cost.

5. **Correct determinant accounting.** The diagonal determinant is
   `p^(sum_i e(p,i))`. Its normalized norm gives exactly
   `sum_i e(p,i)*log p`. Finite sum interchange retains the logarithm.
   Nonlevel prices range over `(m48ExceptionalPlaces D).erase D.N`; the
   same-family Fourier level charge appears once. The existing identity
   receiver handles the remaining eligible primes.

6. **Literal strict cap.** The supplied cost is compared with exactly
   `5*D.rowDim*log(1+D.b^2)*D.budget`. Neither strict receiver adds a
   nonnegative-delta premise or positive-dimension premise. The sharp ordinary
   gain is not spent to enlarge this cap. The separate aggregate-only
   `n*log d` observation remains paper reasoning and is absent from the strict
   candidate chain.

## Fixture and proposal findings

All eight source signatures agree with the pre-body expectations by manual
inspection. The closed fixtures preserve the same binder lists and conclusions
and expand the level formula literally where required. The closed fixtures
import no R3 candidate. Their post-body serialization is explicitly recorded;
the proposal does not mislabel it as pre-body fixture creation.

The relevant pinned Mathlib declarations for finite independent subset
extraction, basis extension, rank/cardinality and finite enumeration were
inspected during the source review. No source-level API mismatch was found.
This does not establish that Lean elaborates the proposed bodies.

## Limits that must remain in the handback

- The complete multi-threshold rank-profile optimum is a paper theorem, not
  one of the eight Lean roots or a compiled Lean result.
- The diagonal rank-profile cost is not the optimum over arbitrary `IndexLe`
  matrices, other finite short carriers, or smaller used translate sets.
- The served diagnostic constrains an affordable rowwise certificate; it does
  not measure any actual physical depth distribution or prove a lower bound
  for the minimum matrix index.
- No actual affordable depth-rank estimate has been supplied. The selected
  index supplier and all scientific closing claims remain open.
- No root is promoted by this review. All eight remain
  `CANDIDATE_UNCOMPILED`, and the retained arithmetic sources still require
  their own source-bound qualification.
