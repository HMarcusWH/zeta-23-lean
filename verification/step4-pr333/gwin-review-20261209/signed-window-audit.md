# GWIN signed-window mathematical audit

Base: `35de178dbbca5700ec884f368ec7849075a296fe`, checked against the live PR by the coordinating agent. This note records source and mathematical inspection, not kernel acceptance.

## Sources actually read

- M51 native Google Doc: https://docs.google.com/document/d/1waw8OV40OEOprQY6uVvnvwhPHHjbyJ45 (revision `AHj4eMR2VxAnUATZfsjqnE2BtK4ZcXWq-V1v7sLv99V2iSlCJt0V7Uekjo9pS70bYxNAQQ7FALb1dRj3ml-wCtNY68tlDWJBLGI`). Full text saved as `M51.md`.
- M50 native Google Doc: https://docs.google.com/document/d/1JmYvvvrmRa9LDN_iwxDh_4YWNYX_MWsS. Full text saved as `M50.md`.
- Retained `OneSidedCriterion.lean`, `PrimeError.lean`, the GWIN Gamma and M51 modules, `OriginalGammaTails.lean`, `SecondScale.lean`, and the actual `RebaseReceivers.lean`.
- Pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`: `Gamma/Basic.lean` and `Stirling.lean` API statements.
- Live source-composition log `48322792001`, with source-only policy tests 17/17 normal and optimized; no proof authority follows from those tests.

## Frozen expected-type routing

The packet's path `verification/step4-pr333/expected/gwin/ExpectedTypes.lean` returns 404 and is not the actual fixture location. The current candidate mapping is:

| Unit | Root suffix | Source suffix | Frozen expected proposition |
| --- | --- | --- | --- |
| GWIN.01 | `common_polar_moment_radius` | `GammaMoments.lean` | `Step4PR333Expected.Weighted.GWIN01` |
| GWIN.02 | `gamma_weight_normalization` | `GammaMoments.lean` | `Step4PR333Expected.AdditionalWeighted.GWIN02` |
| GWIN.03 | `gamma_signed_mean_uniform` | `GammaWindow.lean` | `Step4PR333Expected.GammaSuccessor.GammaSignedMean` |
| GWIN.04 | `gamma_lower_tail_subexp` | `OriginalGammaTails.lean` | `Step4PR333Expected.GammaOriginal.LowerTail` |
| GWIN.05 | `gamma_upper_tail_subexp` | `OriginalGammaTails.lean` | `Step4PR333Expected.GammaOriginal.UpperTail` |
| GWIN.06 | `exists_window_sub_mul_le_gamma` | `GammaWindow.lean` | `Step4PR333Expected.GammaSuccessor.GWIN06` |
| GWIN.07 | `gamma_second_scale_rebase_receiver` | `SecondScale.lean` | `Step4PR333Expected.Rebase.GWIN07` |

All root suffixes above are in `Zeta23.Step4Compression.Analytic.GWIN`; source suffixes are under `Zeta23/Step4Compression/Analytic/GWIN/`. No frozen expected fixture or registry was changed.

`GammaOriginalExpected.lean` blob: `44165bfc7081831e41dfa419f6c16939034a2597`.
`GammaSuccessorExpected.lean` blob: `79d73cab66d5a5f34c3f4d8d7c5da3a50a8bb12c`.
`M51PolarExpected.lean` blob: `2e72051fe875785f7ee8f8c5769fa71b432ccffc`.

## Mathematical findings

1. The actual retained `IsPolar.eventually_moment_le` fixes one radius before the clock, then simultaneously bounds every signed moment. Intersecting its two right-neighborhood events with `(3,4)` preserves the required order. M51 additionally chooses one fixed common constant `B >= 1`. Neither choice depends on the later coefficient.
2. The real Gamma normalization is `Z = k! / 3^(k+1)`. It is positive even at `k=0`. The moment numerator is the absolute value of the signed integral; it is not the integral of the absolute value. Dividing the two raw moment bounds by Z gives exactly `3*t*(1+X)*(3/R)^k` for `X >= 0`.
3. The current frozen GWIN.03 fixture checks that raw bound at arbitrary k. The full eventual, uniform estimate at `k=ceil(t^2/9)` was only assembled inside GWIN.06. The patch adds an explicit `gamma_signed_mean_uniform_eventually` exposing both inequalities, with one eventual event uniform for all `X in [0, exp t]`. Its independent scratch consumer expands all moment hypotheses directly.
4. Both original tails have genuine source bodies in `OriginalGammaTails.lean`; they are not absent merely because the planned file `GammaTails.lean` contains only two scalar helpers. The lower proof uses Stirling with `t >= max(90,27*exp 2)`. The upper proof uses the actual positive negative-loss integrand, rate-three Gamma density and a rate-one majorant. Their scalar and integral statements match the separate frozen expected propositions.
5. The existing GWIN.06 proof is a mathematically sound separate fixed-tilt alternative using rates 6 and 1. Its compensators are nonnegative on the positive half-line, dominate the negative signed loss outside the window, and have normalized masses at most `q/8` each. Together with the signed mean at most `q/4`, the assumed failure on the entire window gives the contradiction. It does not call `IsPolar.exists_window_sub_mul_le` in its proof body. Full proof-value closure, including all imported dependencies, still requires a compiler graph.
6. GWIN.06's actual proof closure uses the tilted-budget helper instead of the two original factorial-tail theorems. `GAMMA_TRANCHE.json` records that alternative explicitly. The seven frozen obligations remain separate; passing GWIN.06 cannot silently mark .04/.05 accepted.
7. M51's linear-window proof uses `k=ceil(K*T)`, with K and C fixed before T and X. It gives the exact GWIN.06 conclusion by eventual containment of `[T,C*T]` in `[T,T^2]`. It does not itself discharge the original quadratic-k intermediate contracts.
8. The actual arithmetic sign is retained: `isPolar_primeError` has untwisted minus twisted orders over `phi(M)*s*(1-s)`, equivalently negative untwisted and positive twisted coefficients over `s*(s-1)`. No multiplicity or principal-character convention was changed.
9. GWIN.07's receiver uses `E(u)=primeError P.d P.N₀ (exp u)` and `E'(u)=primeError P.d 1 (exp u)`. The same `P.d` and same first-scale data D persist. The coefficient `(towerDeg D.s)/#D.thick` is chosen before u, and the rebase receipt is supplied for every admissible u. This is a conditional receiver, with the actual `RelaxedAtScale` premise visible.
10. The retained moment/prime-error input remains credited to Alpöge / Claude / Anthropic, `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. No new independent arithmetic estimate or RH conclusion follows from this audit.

## Scoped edits prepared

- `GammaWindow.lean`: replace the raw positive-rate Gamma integral's complex `exact_mod_cast` with the explicit real Gamma identity, mirroring the already used rate-three real formula; add the complete eventual uniform signed-mean theorem.
- `OriginalGammaTails.lean`: use the same explicit real Gamma integral argument. The original signed loss and factorial/upper-tail propositions remain unchanged.
- GWIN.02 source remains byte-identical.

The real formula change is a deliberate removal of a complex-integral cast boundary. Without a before/after compiler result it must not be described as a demonstrated compiler-bug fix.

## Narrow compiler consumers

- `GammaRawProbe.lean`: positive-rate integral and integrability, explicit independent type consumers, axiom reports. Mathlib-only and independent of IsPolar.
- `GammaMeanExpected.lean`: full eventual GWIN.03 statement reconstructed from the contract, with explicit common signed-moment hypotheses and the full coefficient interval.

Compilation and full dependency/alternate-kernel dispositions are recorded separately by the coordinating agent. Source inspection alone does not accept a unit.
