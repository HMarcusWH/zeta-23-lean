# Native analytic foundations: checked implementation and remaining scope

## Snapshot and validation

The six files below form one completed implementation tranche. Every file was
freshly compiled in dependency order against the repository's exact Lean
`4.33.0-rc2` runtime and Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129` source/cache. Each compiler invocation
exited zero. Source and object hashes, invocation scope, and compiler-log paths
are recorded in `FINAL_NARROW_BUILD.json`.

This statement applies to these six modules, not a whole-repository build or
the complete native spectral route. Independent expected-type consumers and
standard-axiom gates are owned by the integrating reviewer; their evidence
must be recorded separately and must not be inferred from this author's build.

No source in this tranche contains `sorry`, `admit`, a custom axiom, unsafe
proof evaluation, a terminal import, or an RH/zero-exclusion hypothesis.

## Definitions and theorem scope

| Module | What is actually proved | Boundary |
| --- | --- | --- |
| `Source.lean` | Actual Möbius prefix, fixed parity tail, consecutive repair blocks, exact rational/real source definitions, support and block rules, and genuine rational-to-real transport of weights, sums, reciprocal sums, repair constants, and repaired weights. | This is an explicit native implementation of the written source. Any integration claim equating it to an existing differently named repository source needs its own equality theorem or independent literal-definition fixture. |
| `ParitySums.lean` | Möbius doubling identities, finite odd/even partition and halving formulas, both actual raw-source parity formulas, and finite divisor-floor inversion. | The complex Dirichlet polynomial/series recurrence part of A02 is not implemented here. |
| `Repair.lean` | Equal block cardinalities, the actual reciprocal gap bound `D ≥ 1/12`, positivity/nonvanishing, both exact repaired moments, and uniqueness of the two repair constants. | Public real source roots discharge the determinant hypothesis. Generic field-valued algebra helpers alone are not presented as the source theorem. |
| `CoefficientBounds.lean` | Elementary reciprocal Möbius bounds `|m(N)| ≤ 1` and `|mₒ(N)| ≤ 2`, actual moment and repair bounds, an explicit uniform parameter cap, and cap 49 for each of the three basis sources. | Uses finite divisor inversion and parity only; no cancellation or zero-free-region estimate is assumed. |
| `Residual.lean` | The actual floor residual is zero on `[1,J+1)`, is constant on nonnegative half-open integer unit cells, admits its fractional-part formula, is uniformly bounded in its real argument, has a positive common period `(2J)!`, and has exact zero integer mean over that period. | A continuous Lebesgue/interval integral of the residual is not defined or evaluated here. The unit-cell theorem supplies a bridge toward that next obligation. No infinite energy or Mellin identity is asserted. |
| `GramAlgebra.lean` | An exact coordinate sum-of-squares identity, its norm consequence, and the correct half-sum combination of two potentially overlapping lower bounds. | The arithmetic covariance lower bounds are explicit premises. This helper does not establish A16 or full Gram conditioning. |

The finite source results are generally stronger in their cutoff quantifier
than the dyadic statement: the repair, uniform cap, boundedness, periodicity,
and integer-mean roots hold for every positive even natural cutoff `J` and
every real parameter pair `(o,e)`. The prefix theorem needs neither the even
nor positive-cutoff premise; its interval hypotheses already handle the empty
case. The parity formulas include the zero cutoff. Bounds on individual
coefficients quantify over every natural index, including zero and indices
outside the source support.

## Uniform coefficient cap

The proved cap is the literal function

```text
C(o,e) = max(1,
  max(|o|,|e|)
  + 12 (|1-e| + |o| + |o-e|)
  + 4 (2 + |o| + |e|)).
```

`repairedWeight_abs_le_cap` proves `|w_d| ≤ C(o,e)` for every index at every
positive even cutoff. `basis00_coefficient_cap`, `basis10_coefficient_cap`,
and `basis01_coefficient_cap` specialize this to the shared bound 49 at the
three exact basis pairs `(0,0)`, `(1,0)`, and `(0,1)`.

The essential proof of the elementary reciprocal bound is native: finite
Möbius divisor inversion gives
`N*m(N) = 1 + Σ μ(d) fract(N/d)`. The `d=1` term vanishes. The remaining
`N-1` summands have magnitude at most one, giving `|N*m(N)| ≤ N`.
The odd-prefix bound then follows by induction from its halving recurrence.

## Dependency graph

| Module | Native imports |
| --- | --- |
| `Source` | None; Mathlib and Lean tactics only |
| `Repair` | `Source` |
| `ParitySums` | `Source` |
| `CoefficientBounds` | `Repair`, `ParitySums` |
| `Residual` | `Repair`, `ParitySums` |
| `GramAlgebra` | None; Mathlib only |

The finite theorem `moebius_floor_sum` is in `ParitySums`, not `Residual`.
This permits coefficient bounds and residual facts to share divisor inversion
without an A03/A04 dependency cycle. The theorem's namespace and public name
did not change when moved. `CoefficientBounds` is a separate module and must
be included explicitly in narrow-build and qualification module lists.

## Material independent-audit correction

The first cast contract used an outer `: ℝ` annotation on a field-polymorphic
term. Independent source fixtures exposed that Lean could infer the source
field itself as `ℝ`, making that original statement weaker than intended.
All affected declarations now explicitly force the inner field to `ℚ`, for
example `((rawWeight J o e d : ℚ) : ℝ)`. The genuine transport theorems were
reproved and compiled. See `CAST_CONTRACT_AUDIT_CORRECTION.md`; earlier green
logs are retained as history and are not evidence for the corrected contract.

## Work-package disposition

The original 69-package specification is not modified or relabelled by this
tranche. A status overlay should identify checked roots and exact remaining
obligations. In particular:

- A01 has concrete source and genuine rational/real transport foundations.
- A02 has actual finite real parity identities and recurrence; complex
  Dirichlet identities remain open.
- A03 has the actual nonsingular repair, both exact moments, uniqueness,
  explicit parameter cap, and the three basis cap-49 roots.
- A04 has the actual prefix, unit-cell, bound, period, and discrete mean roots;
  a separately stated continuous integral mean remains to be formalized.
- A05–A18 are not completed by these foundations. `GramAlgebra` supplies only
  explicitly conditional algebra for a later covariance argument.

The complete-energy definition, convergence and cross-term summability,
energy/integral identity, complex Mellin formula, Perron and zero-location
analysis, pole contradiction, actual arithmetic Gram lower bounds, and any
terminal equivalence or RH endpoint remain distinct obligations. A wrapper
that assumes those results would not complete them.
