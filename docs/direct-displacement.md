# Direct displacement closure from arithmetic windows

This November candidate uses the original TopG/VWin supplier. The two endpoints in the [4 December referee edition](../papers/2026-12-04/master/README.md) use the native literal-window supplier. The [route inventory](../verification/native-three-proof/ROUTES.json) identifies the declarations and the [1 December run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) records their checks.

This route consumes the same complete arithmetic windows as the
[direct-window spectral route](direct-arithmetic-window.md). It compares their
positive-part energy upper bound directly with the existing eventual energy
growth forced by a nonzero maximal zero displacement. Its terminal is
`Zeta23.RHReference.riemannHypothesis_direct_displacement`.

**Verification status:** source implementation candidate. The conditional
consumer, complete arithmetic supplier, common terminal, and exported proof
have separate checks. Acceptance of this route requires a fresh
`DIRECT_DISPLACEMENT_ACCEPTANCE_V1` receipt for its exact head/tree and run.
Neither the older compact/Perron receipt nor a direct-window spectral receipt
certifies this new composition.

## The unchanged arithmetic boundary

The literal source includes every prime power through the von Mangoldt function:

\[
G(x)=\sum_{n=1}^{\lfloor x\rfloor}\Lambda(n)(x/n-1)
      -x\log x+(1+\gamma_E)x.
\]

The existing `DirectArithmeticWindowSupply` contract is

\[
\forall t>0\;\forall B\in\mathbb R\;\exists Y\ge\max(B,2)\;
\forall x\in[Y,Y^{3/2}],\quad G(x)\le x^{1/2+t}.
\]

The complete real interval and the ordering of its quantifiers matter. There
is no estimate between the supplied windows. The already implemented
`principal_literal_windows` supplies precisely this contract from the pinned
original Alpöge development, after principal-character normalization and the
definitional equality between the original `Formalism.Gz` and native `literalG`.

Define the existing native energy

\[
E(Y)=\int_Y^{Y^{3/2}}\frac{\max(G(x),0)^2}{x^2}\,dx.
\]

The established window integration lemma gives, for a complete window with
`G(x) <= A*x^(1/2+t)`, `t > 0`, and `A >= 0`,

\[
E(Y)\le\frac{A^2}{2t}Y^{3t}.
\]

A one-sided upper bound is sufficient because the integrand uses the positive
part. The existing `cofinal_energy_upper_of_windows` preserves cofinality.
There is no new source function, integral, normalization, or supplier premise.

## The direct contradiction

Let

\[
a=\sup\bigl(\{0\}\cup
\{|\Re\rho-1/2|:\rho\text{ is a nontrivial zeta zero}\}\bigr).
\]

The existing `displacement` is nonnegative and at most `1/2`. Its growth theorem
states that, for every `0 < h < 3*a`,

\[
\forall^{\infty}Y,\qquad Y^h\le E(Y).
\]

For the RH conclusion, suppose `a > 0`. Choose `t = a/3` and `h = 2*a`.
The arithmetic windows then supply cofinally many scales with

\[
E(Y)\le\frac{3}{2a}Y^a,
\]

while the growth theorem supplies `Y^(2*a) <= E(Y)` at every sufficiently
large scale. Select a good arithmetic window after both that threshold and
the threshold where `Y^a > 3/(2*a)`. The two bounds would imply

\[
Y^{2a}\le\frac{3}{2a}Y^a,
\]

which contradicts the selected threshold. Therefore `a = 0`. Every actual
nontrivial zero has displacement at most `a`, so the exact stock Mathlib
`RiemannHypothesis` follows.

The formal consumer also exposes the useful fixed-rate statement: a cofinal
energy bound `E(Y) <= C*Y^kappa` with nonnegative `kappa` confines maximal
displacement to `kappa/3`. A complete-window upper with fixed positive `t`
therefore confines displacement to `t`. Supplying every positive `t` forces
zero displacement. Strict exponent separation, rather than a bound at the
endpoint `h = 3*a`, drives the argument.

## Why cofinal windows suffice

The eventual lower bound is known before the arithmetic window is requested.
For a fixed exponent gap, its onset and the power-domination threshold are
finite. The cofinal supplier accepts their maximum as its input `B` and returns
one scale beyond both. Both inequalities then concern the same `literalGEnergy Y`.

Two arbitrary cofinal sets need not intersect. This proof does not make that
inference: its lower-bound set contains every sufficiently large scale. It
also neither assumes a zero attaining the supremum nor assumes the zero set
is nonempty; those cases are handled by the existing displacement definition
and the strict-exponent growth theorem.

## Two consumers, one supplier

```mermaid
flowchart TD
  A["Original arithmetic inputs"] --> W["Complete literal windows"]
  W --> E["Cofinal energy upper"]
  E --> S["C1 and generated pair"]
  E --> D["Displacement growth contradiction"]
  S --> RS["Existing spectral RH terminal"]
  D --> RD["Direct displacement RH terminal"]
```

The new deduction bypasses finite detectors, full moment-slice comparison,
C1, and the generated even/odd pair as terminal consumers. Those constructions
and the existing spectral terminal retain their source and statements. The
compact/Perron terminal is also retained separately.

The full four-step construction remains the place to study fingerprinting,
finite no-hide results, synchronized source transport, and the generated-pair
contradiction. The new route exposes a shorter consumer of the arithmetic
boundary, with its own proof dependency audit.

## Source and declaration map

| Source | Role |
| --- | --- |
| [`DirectWindowContract`](../Zeta23/RHReference/DirectWindowContract.lean) | Existing complete-window and cofinal-energy definitions. |
| [`DirectWindowEnergy`](../Zeta23/RHReference/DirectWindowEnergy.lean) | Existing positive-part integration on the supplied window. |
| [`DisplacementGrowth`](../Zeta23/OPICATerminal/DisplacementGrowth.lean) | Existing maximal displacement and eventual energy-growth theorem. |
| [`DirectDisplacementClosure`](../Zeta23/RHReference/DirectDisplacementClosure.lean) | Fixed-rate confinement, zero-displacement closure, and the conditional RH theorem. |
| [`DirectWindowSource`](../Zeta23/RHReference/DirectWindowSource.lean) | Existing original-to-native identity and unconditional window supplier. |
| [`DirectDisplacementAdapter`](../Zeta23/RHReference/DirectDisplacementAdapter.lean) | Apply the conditional theorem to `principal_literal_windows`. |

The new conditional roots are
`displacement_le_of_cofinal_energy_upper`,
`displacement_le_of_cofinal_literal_windows`,
`displacement_eq_zero_of_direct_windows`, and
`riemannHypothesis_of_direct_windows_via_displacement`.

The adapter declares
`riemannHypothesis_direct_displacement : RiemannHypothesis`, with no residual
explicit or implicit arithmetic premise. That source declaration does not
substitute for its complete build, dependency audit, and independent replay.

## Attribution, dependency scope, and verification

The arithmetic remains Levent Alpöge's original development with Claude and
Anthropic at the same pinned source commit. The native energy-growth theorem
retains attributed conditional Landau-window and pole analysis. This route
does not claim a second independent arithmetic construction or a Dirichlet-GRH
extension.

The shorter terminal does not by itself make the original supplier's large
source import closure smaller. Proof declaration dependencies, module imports,
source lines, build memory, and export size are measured separately. The audit
checks the positive route dependencies and excludes completed upstream
RH/GRH endpoints, the compact fixed-strip/Perron route, and the spectral C1 and
generated-pair consumers from the new terminal's declaration closure.

The [verification guide](../verification/direct-displacement/README.md) specifies
the isolated stage, exact statement consumer, allowed logical axioms, fixed
source/compiler/checker pins, fresh export, and eight-phase acceptance.
The existing spectral native consumer is also rebuilt as a separate regression
under the unchanged default verification profile. Its receipt is not substituted
for any phase of the new route.

The successor source policy is pinned to direct-window parent commit
`55e4ec2e47683814e0938fd52ac051d49a298020`, tree
`cc3e5cd6a068c322a4ecae8bdb823ed2332ea1f1`. Historical policies and proof receipts
retain their recorded scopes. Canonical generated products are regenerated by
the existing producer and reviewed as a separate generated delta.
