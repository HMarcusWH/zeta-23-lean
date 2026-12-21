# Native Round 8 proof construction

This change starts the native reconstruction on the merged Step 4 baseline. It
contains eight real Lean modules and four independently written expected-type
consumers covering 44 selected theorem roots. The original 69-package proof
specification is preserved byte for byte under `specification/`.

The emergency integration baseline is
`ea9772aebc3abed9c655dfa9068ad52c26a3e3ee`, with tree
`1c768958c7d18b37036d3f760123636c3958f968`. PR340 was merged into the repaired
PR333 branch, then PR333 was merged into main. Both publication commits retain
the exact sealed composition tree. The original 186 contract units, 49 PR340
research roots, toolchain pins, historical source policies and protected
compiler shards remain separate from this new scope.

## What is implemented

| Source module | Mathematical content |
| --- | --- |
| `ExactPrefixEnergy/Source.lean` | Actual Möbius prefix, fixed parity tails, two consecutive repair blocks, exact rational and real constructors, support identities and genuine rational-to-real transport. |
| `ExactPrefixEnergy/ParitySums.lean` | Möbius doubling, finite parity and halving identities, the two raw-source moment formulas, and finite divisor-floor inversion. |
| `ExactPrefixEnergy/Repair.lean` | Equal repair-block sizes, the actual harmonic determinant bound `D ≥ 1/12`, both repair equations and uniqueness. |
| `ExactPrefixEnergy/CoefficientBounds.lean` | Elementary reciprocal Möbius bounds, the actual uniform coefficient bound and cap 49 for each of the three basis sources. |
| `ExactPrefixEnergy/Residual.lean` | Exact prefix vanishing, fractional-part representation, boundedness, a positive common period, constancy on nonnegative unit cells and zero integer-period sum. |
| `ExactPrefixEnergy/GramAlgebra.lean` | Coordinate SOS identity and a receiver that combines overlapping lower bounds with the necessary factor. Its arithmetic covariance assumptions remain explicit. |
| `ThetaPrimeBands/Scale.lean` | Printed scale arithmetic, admissible delta selection, positive numerical margin and exact real-power identities. |
| `TensorComparison/Digits/FiniteIdentities.lean` | The actual bit polynomial at orders two and three over a general commutative ring, including idempotent expansions, plus the first Dwork slope identity. |

All live modules are under `Zeta23/Step4Compression/Native/`. The source and
fixture inventory is frozen in
`verification/round8-native-20261214/FOUNDATIONS_REGISTRY.json`.

For every positive even cutoff `J`, the actual repaired source satisfies

\[
\sum_{d=1}^{2J}w_d=-2,\qquad
\sum_{d=1}^{2J}\frac{w_d}{d}=0.
\]

The coefficient theorem applies to every real parameter pair `(o,e)` and every
natural index, with

\[
C(o,e)=\max\!\left(1,\max(|o|,|e|)
+12\bigl(|1-e|+|o|+|o-e|\bigr)+4\bigl(2+|o|+|e|\bigr)\right).
\]

It proves `|w_d| ≤ C(o,e)` and the three explicit basis bounds `|w_d| ≤ 49`.
These are universal finite-source theorems; no RH, zero-free-region or
asymptotic Möbius cancellation assumption supplies them.

## Corrections found during review

The supplied build order called a large analytic tranche a fast first wave.
Complete Mellin identities, Plancherel, uniform Perron estimates and full Gram
conditioning require separate proof work. This PR gives the finite source
foundation its own scope instead of marking those later packages complete.

Independent constructor consumers also exposed a Lean coercion issue. In an
implicitly field-valued expression, `(rawWeight J o e d : ℝ)` can choose the
real field first and cast rational arguments. The corrected transport theorem
forces the rational value before its real cast:

```lean
((rawWeight J o e d : ℚ) : ℝ)
```

The same correction applies throughout the repair constants. The final source
and independent fixtures use explicit inner rational annotations. Earlier
development logs with the weaker elaborated statement are not qualification
evidence for the intended transport.

The inspected upstream tensor implementation also uses different Lean/Mathlib
pins, scale parameters and upper/lower interfaces. Its terminal is not imported
into this scope. The detailed compatibility and quantifier audit is retained in
`audit/NATIVE_PLAN_AUDIT_2026-12-14.md`.

## What the verification means

The narrow runner compiles fresh project objects with the preserved Lean
`4.33.0-rc2` runtime and exact Mathlib revision
`51e6992efd06126df61a496bebf8f49482a4e129`. It authenticates source/fixture
hashes, host configuration, dependency source revisions and the runtime receipt;
compiles the independently written consumers; and checks every selected root's
axiom report against `propext`, `Classical.choice` and `Quot.sound`.

Three deliberately false consumers exercise the actual type boundary: a
negated Möbius prefix, repaired mass `+2` instead of `-2`, and a changed bit
polynomial coefficient. A missing module, setup failure, timeout or unrelated
compiler error does not count as a successful negative control.

Dependency objects may be cached. The resulting label is
`LOCAL_OR_CI_NATIVE_FOUNDATIONS_ONLY`. This does not substitute for two full
dependency rebuilds, independent alternate-kernel replay, four-channel
declaration-closure qualification, canonical freshness or scientific admission.
Those requirements remain as written in the preserved specification and are
explicitly pending. The existing qualification programs are unchanged.

## Remaining proof work

The original registry's 69 package records remain unchanged and open. The
separate implementation status describes the proved foundation subsets without
closing the larger packages. In particular:

- A02 still needs the complex Dirichlet recurrences.
- A04 has an exact integer-period mean and unit-cell bridge; the continuous
  integral statement remains to be formalized.
- A05–A18 still need the complete-energy, Mellin/Perron, exact exponent and
  arithmetic Gram arguments. The coordinate algebra does not establish source
  conditioning by itself.
- The P-series still needs the analytic construction of actual regular prime
  bands and the prime-excess implication. Scalar scale identities do not prove
  P00 or P10.
- The T-series still needs the modular plane, adelic height and envelope, one
  common geometric/residue-functional family, and both actual comparison bounds.
  The finite identities do not establish T33 or the tensor branches.
- C01–C04 remain open. No new RH endpoint or equivalent-strength assumption is
  supplied by this PR.

The next mathematical implementation should follow the audited dependency graph
with literal expected contracts frozen before each proof body. The next
qualification step should reuse the preserved stock/alternate infrastructure in
a separately reviewed R8 profile rather than widening an existing acceptance
scope.
