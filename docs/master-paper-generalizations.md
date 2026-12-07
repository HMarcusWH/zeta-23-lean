# Generalized proofs for Papers XXXIV and XXXV

These modules supplement the master paper's weighted confinement and
weighted-to-literal rate transfer. The baseline is
[the exact native rate-transfer stack](https://github.com/HMarcusWH/zeta-23-lean/tree/088b0d2cd35d014a21f69825a15820285a497456).
The weighted arithmetic remains the development of Levent Alpöge with Claude.
The generalized results use its weighted remainder and pole data without
identifying the weighted and literal ramps.

Statement numbering follows the 29 November 2026 research plans for Papers
XXXIV and XXXV. Their [29 November PDF editions](../papers/2026-11-29/README.md) use this numbering. Use the [4 December journal and companion statement map](../papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv) for the consolidated papers.

## Paper XXXIV

| Statement | Lean source |
| --- | --- |
| XXXIV.1, weighted Mellin residues, pole visibility and the shifted Landau input | Inherited `PrimeErrorSource`, `PolarToPoleData` and `WeightedPoleData`. The adapter includes a compiler repair preserving the theorem types. |
| XXXIV.2, real moment localization for p > 1 with the exact Hölder constant, and the separate p = 1 bound | `GeneralPositiveEnergyWindow` |
| XXXIV.3–4, a fixed prime for each actual right zero, then family growth below pL times displacement | `GeneralWeightedGrowth` |
| XXXIV.5–6, global quantitative displacement and finite-height confinement for a fixed prime | `RegionalDisplacement` |
| One prime for a finite set of right zeros and a cofinal exponent sequence | `RegionalDisplacement` |
| Limiting energy invariant lower bound and exact synthetic power-source energy | `WeightedEnergyInvariant` and `GeneralPositiveEnergySharpness` |
| Arithmetic upper transfer for arbitrary positive real moments | `GeneralWeightedArithmeticUpper` |

Here L is the weighted window exponent and p is a real moment. The localization
and growth route takes p ≥ 1 and L > 1. Its legacy specialization uses p = 2
and L = 3/2 and recovers the definition with denominator x². Confinement compares
a cofinal upper bound for one selected prime with that same prime's eventual
lower bound. The family growth theorem selects an actual right-half zero using
a strict displacement gap and does not require a maximizing zero.

## Paper XXXV

| Statement | Lean source |
| --- | --- |
| XXXV.1, exact half-autocorrelation of the truncated exponential | `ExponentialAutocorrelation` |
| XXXV.2–4, Fourier dictionary, compact-test Weil limit and centered literal envelope | Inherited `ExponentialTest`, `ExplicitFormula`, `AbelNormalization` and `DisplacementBound` |
| XXXV.5–6, left-endpoint rate and simultaneous transfer at every scale u ≥ 1 | `GeneralizedRateTransfer` and `GeneralizedLiteralRateTransfer` |
| A single auxiliary prime and envelope constant before p and L are chosen | `GeneralizedLiteralRateTransfer` |
| XXXV.7, full literal windows at the cofinal weighted horizons | `GeneralizedLiteralRateTransfer` |
| Production of the exact native 3/2 literal windows | `GeneralizedWindowSupply` |

The scalar rate proof separates the weighted observation exponent L from the
literal evaluation exponent U. On the same power window, U = L gives the
amplitude factor (1 + C)^(1/p). Taking U = 3/2 supplies the exact native
window even when the weighted observation window is shorter. The cubic
specialization is stated with the original weighted energy, and the synthetic
power model concerns the abstract energy formula.

## Verification boundary

`verification/master-paper/ROOTS.json` is the paper-to-audit declaration
inventory. The workflow reconstructs the Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` stage from the pinned sources,
compiles the exact overlay, checks independent expected types, audits each
declaration closure, and runs fresh stock replay. The artifact ties the proof
and audit logs to one head, tree, run and attempt. A local compatibility build
provides development evidence only.

The [29 November generalized proof run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257953464) passed at `b4e8e58f` for the declarations in this profile. For the inherited RH endpoints and their separate verification, see the [route and receipt index](../verification/README.md). Formal project admission remains open.
