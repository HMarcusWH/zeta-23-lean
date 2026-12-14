# Independent P00 regular-data correspondence audit

The runtime/qualification agent checked the proposed `RegularData.lean` against
Definition 3.2 and equation (3.4) in the original archived ERH paper, printed page
20. The page was both text-extracted and visually inspected. This review is
independent of the module author. It is a correspondence review, not admission of
the entire paper or a proof that a regular family exists.

## Exact sources reviewed

- Archived paper: `research/round8-native-20261214/specification/sources/ERH.pdf`.
  SHA-256: `95af7eae4661b66b4a4b2e21ca84f96dcb7558a5cde6b7ef7611898bea903ac1`.
- Proposed module: `Zeta23/Step4Compression/Native/ThetaPrimeBands/RegularData.lean`.
  Reviewed SHA-256: `9b4eb81215d40fe18c2ed6c542d4d9cfdc96715be22b87fc01478097fc417670`.
- Frozen mathematical contract: `verification/WORK_PACKAGES.json`, package P00,
  in the original specification archive; and the archived theta bridge.

## Correspondence

| Printed condition | Proposed actual data or predicate | Assessment |
|---|---|---|
| Fixed rational prime and fixed delta before the scales and bands | `FixedParameters`, with primality and `admissibleDelta`; family parameter rather than per-scale fields | Correct order |
| `a = 1/2 - delta`, `xi = delta/1000`, `m = q^u` comparable to `X^a` | Frozen Scale definitions, `multiplicityScale`, `horizonScale`, and `printed_scale_exact` | Exact-scale specialization explicitly permitted after Lemma 3.3 |
| Compact bands, positive support, trimmed core contained in the outer band | Actual finite unions of strictly separated nondegenerate closed intervals; `core_subset`, `L_support`, `H_support` | Correct; core support follows from containment |
| At most a fixed power of m components; ordinary lengths and positive gaps at least the inverse fixed power | `PolynomialBandGeometry` for all three bands with one family-level B | Correct; strict separation represents touching components after merging |
| H has order log(m) components and logarithmic lengths/gaps bounded by positive constants | `LogarithmicBandGeometry`, with one family-level R at least one | Correct; one enlarged R can cover all finitely many fixed comparison constants |
| L is a multiplicative fundamental domain, allowing only endpoint overlaps | Every positive orbit meets L; a second representative under nonzero integer power has both representatives among the actual endpoints | Correct for fixed prime q greater than one |
| Logarithmic measure equals log(q) | Literal Lebesgue integral of inverse coordinate, `L_log_measure` | Correct construction, no surrogate functional |
| Core separated from the complement and logarithmic trimming loss at most m^-3 | Pairwise absolute-distance lower bound, `trim_loss` for the actual set difference | Correct metric and measure |
| Conditions eventually with constants independent of scale | `RegularFamily` fixes B, R and a starting natural index before requiring every later scale | Correct natural-index exact-scale family |
| Prime excess uniform over every real dilation in H, separate from regularity | `PrimeExcess` quantifies every member of actual H and uses actual weighted rational primes | Correct separation; the geometric lower is not given an arithmetic premise |

## Prime-sum completeness

An earlier inspected draft proved every eligible prime lay below a derived
natural floor cutoff but had not yet stated equality to the all-prime sum. The
reviewed module now includes `prime_band_hasSum` and
`prime_band_sum_independent_of_bound`, in addition to
`eligible_prime_in_range` and `regular_eligible_prime_in_range`. These address the
finite-support obligation explicitly. The cutoff is derived from the positive
scale, positive dilation and the actual upper support; it is not numerical
truncation data.

## Scope and downstream obligations

No geometric or quantifier condition from the rational specialization of
Definition 3.2 was found missing. This is the specialization K = Q, d = 1 and
h = identity; it is not a formalization of arbitrary number-field regularity.
A natural number exponent B and a single enlarged R give a sufficient eventual
form of the printed fixed-constant conditions. The separate analytic and mesh
construction still must produce these actual bands and their regularity proofs.
The frozen module now also supplies the actual limit theorems
`multiplicity_scale_tendsto_atTop` and `horizon_scale_tendsto_atTop`, for every fixed
prime/delta parameter record. Both have compiled with the independent expected
consumer. Thus growth along the same natural-index family is an explicit theorem,
rather than an unproved consequence of the scale definitions.

This review does not certify the imported tensor theorems, a complete P00
work-package acceptance campaign, full native proof completion, Step 4, or RH.
Those gates remain separate and open.
