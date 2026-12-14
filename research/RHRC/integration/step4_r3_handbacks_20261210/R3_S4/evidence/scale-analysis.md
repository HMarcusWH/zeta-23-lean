# R3 S4 common-scale audit and new exponent-credit obstruction

Source inspected: `9f62bf89b4e86adcdfea155c2322859bed000bdd` in the isolated
R3 S4 checkout. This note distinguishes a mathematical derivation from
uncompiled Lean candidate source. No independent supplier is admitted.

## 1. Exact universal contract

`M48ShortWitnessData.lean` defines `M48Normalization D` with one positive
rational `q` and one integral generating set `S` spanning the ramified
column space. The norm bound concerns every generator, every translate and
every complex embedding. The index bound then quantifies over **every**
finite translate set `t`, every natural `n`, and every `y : Fin n → D.rows`
whose members lie in the `q`-scaled projected image of the **entire**
`integralRamified` set. Its price is

`t.card * finrank ℂ D.Column * D.budget`.

This price does not grow with the number of repeated caller rows. Empty
families, dependent families, all eligible finite places and coprime
multifold twists are present in the literal `IndexLe` definition. The
exceptional-place charge must be selected before the local place and
twist. A selected prefix and one successful finite matrix do not establish
this universal contract.

## 2. Current dependency inventory

| Source/result | What it supplies | Boundary |
|---|---|---|
| `M48UnmarkedScale.projected_integral_of_unmarked_scale` | Actual integral rows at the unmarked exponent for every input, translate, place and allowed twist | Retains the collision gauge, seesaw and good-projector arithmetic |
| `zero_index_of_unmarked_scale` | Identity matrix for all finite caller families, including empty/dependent families | Does not cover ineligible served primes at the hybrid exponent |
| `M48HybridNormalization.exists_hybrid_rational_scale` | One positive rational with the prescribed hybrid valuations and at least `log d` ordinary saving | Existing statement discards the exact larger savings |
| `hybrid_short_norm` | Actual spanning integral source with an extra `2 log d` squared-norm credit | Retains the original Archimedean arithmetic |
| `m48_level_projected_index` | Level-prime Fourier preimage with the original level charge | Retains `exists_indexDvd_fourierOp_pow` |
| `hybrid_short_index` | Universal index bound at the hybrid scale | Exceptional branch invokes retained `exists_indexDvd_Bmu_divisible`; it is not strict independent supply |
| `M48ServedClearance` | Actual universal annihilator and quotient-pivot clearing matrices | Depth distribution remains unbounded at the required price |
| `M48ProjectedRank` | Exact determinant product from individually cleared quotient generators | Generator/depth premises are explicit; no arithmetic profile estimate |
| `S4.height_completion_receipt` | Full same-family Gram completion and quarter-price budget from `M49TaggedReceipt` | Conditional on that receipt; retains positive-row reciprocal height and `m49_gamma_height_donor` |
| `S4.IndependentSupplier` | Existing .05/.06/star/upper composition | It obtains the receipt through `m50_tagged_supply_of_m48_hybrid` and later uses the M51 selector candidate |
| `S4.Terminal` | Existing terminal composition | It inherits those retained/unfinished dependencies; no promotion follows |

The new scale-credit source uses none of the retained final marked-index,
short-forms or prime-upper proof values. Its imports still contain retained
arithmetic definitions and estimates. This is a source inspection, not a
completed transitive four-channel dependency audit.

## 3. Preserve all exponent savings exactly

Write `B = D.budget`, `L = D.logB`, and set

\[
U=D.\mathrm{nonsplitPrimes}\cup\{D.N\},\qquad
a_p=D.\mathrm{retainedScaleExponent}(p),\quad
b_p=D.\mathrm{hybridScaleExponent}(p).
\]

Define the finite real sums

\[
A_{\rm ret}=\sum_{p\in U}a_p\log p,\qquad
A_{\rm hyb}=\sum_{p\in U}b_p\log p,\qquad
R=A_{\rm ret}-A_{\rm hyb}
  =\sum_{p\in U}(a_p-b_p)\log p.
\]

The retained rational-product construction provides one `q > 0` with
`log q = A_hyb` and the specified valuation at every prime. There is no
need to forget this equality and retain only `log q + log d ≤ A_ret`.

The same Archimedean proof as `hybrid_short_norm` gives the more general
statement: for **any real** credit `C`, if

\[
\log q+C\le A_{\rm ret},
\]

then an integral spanning source has, for every translate and embedding,

\[
\|\Theta_1(q\,\mathrm{projectedPoincare}_s\phi)\|_\sigma^2
\le \exp(H-mr+LB-2C).
\]

The construction still selects one rational and integral source before
caller families. The proof retains the projection surcharge, seesaw,
short-column spanning and original height/allowed-loss estimates. It
does not supply a local index bound.

For a positive integer `c`, let `q' = c q`. Then

\[
\log q'=A_{\rm hyb}+\log c,\qquad C=R-\log c.
\]

Thus `log c ≤ R` is a sufficient condition for preserving the original
Archimedean cap with the rescaled rational. This is the entire saving
from the canonical exponent changes. It is **not** asserted to be the
maximum possible Archimedean slack of the actual forms: other inequalities
in the existing norm estimate may have unused slack, and a different
construction could exploit it.

## 4. New actual cap on that credit

The hybrid exponent is at most the retained exponent, so every summand
in `R` is nonnegative. At `d`, the known integer inequality
`b_d + 1 ≤ a_d` gives `log d ≤ R`.

At an eligible unmarked prime,

\[
a_p=\lfloor 3\,\mathrm{loss}_p-\mathrm{gain}_p\rfloor,
\quad
b_p=\lceil m\,\mathrm{collisionSum}(p,\varnothing)
                 +\mathrm{loss}_p-\mathrm{gain}_p\rceil.
\]

The floor/ceiling inequalities therefore give

\[
a_p-b_p
\le 2\,\mathrm{loss}_p-m\,\mathrm{collisionSum}(p,\varnothing)
\le 2\,\mathrm{loss}_p
=\tfrac23\mathrm{allowedLoss}_p.
\]

At every ineligible prime `a_p=b_p`, and `allowedLoss` is nonnegative.
Multiplying by the nonnegative `log p`, summing over `U`, and using the
actual retained `sum_allowedLoss_mul_log_le U` gives the new bound

\[
\boxed{\quad 0\le\log d\le R\le \tfrac23 B.\quad}
\]

The level prime is not in the nonsplit set and cannot be eligible. It
contributes zero exponent credit. Its existing Fourier determinant
charge is still required once. This result is independent of the retained
final marked-index supplier: it uses the actual floor/ceiling definitions,
nonnegative collision mass and the scalar allowed-loss sum.

## 5. Residual served-prime clearance after every affordable integer shift

Fix the actual served parameters `d=9239`, `p=535919` and let
`h=D.m48ProjectedClearance p`. The baseline source proves

\[
(L^{41}-1)B<h,\qquad \log p\ge1.
\]

Suppose `u : ℕ` can be purchased from all the exponent credit, so
`u log p ≤ R`. Then `u log p ≤ 2B/3`. Natural subtraction satisfies
`h ≤ u+(h-u)`, including the case `u≥h`. Consequently

\[
\begin{aligned}
(h-u)_+\log p
&\ge h\log p-u\log p\\
&>(L^{41}-1)B-\tfrac23B\\
&=\boxed{(L^{41}-\tfrac53)B}.
\end{aligned}
\]

For any positive integer `c` with `p^u ∣ c`, one has
`p^u ≤ c` and hence `u log p ≤ log c`. Thus the same conclusion holds
whenever `log c ≤ R`. Taking `u` to be the full `p`-adic exponent of `c`
shows that spending the entire exponent credit cannot remove the huge
uniform-clearance charge at this served fixture.

The residual formula has a direct actual-source interpretation. If
`p^h y` is integral and `p^u ∣ c`, then `p^(h-u)_+ c y` is integral:
write `r=min(u,h)` and `c=p^r a`; the left scalar is `p^h a`.
Multiplication by the natural integer `a` preserves the valuation-ring
submodule of integral rows. This works for every translate and source
input, and for all allowed places and twists, after choosing the single
global `c`. Dependent and empty caller families are unaffected. Tested
individual depths would similarly become positive parts of their old
depth minus `u`, but their distribution remains a missing arithmetic input.

### Scope of the obstruction

This is a new obstruction to rescuing the **sufficient uniform clearing
formula** by spending all canonical hybrid exponent savings. It does not
say that the actual physical determinant optimum has that cost. It does
not identify the physical lattice with the R2 diagonal model. It does
not prove that the original existential `M48Normalization` is false, nor
exclude a different rational-scale design that changes other valuations,
finds additional actual norm slack or exploits cheap physical directions.

## 6. Candidate and fixture status

Independent literal fixture:
`verification/step4-pr333/r3-s4-20261210/expected/CommonScaleBudgetExpected.lean`.
Its pre-candidate commit is `6bff0f673b8444035bbde51d4a2e942b9af5f254`;
SHA-256 `f1a91a201c71c6db01bcb16bb074264c6a599043ea4ffacfae97a03e64a6dd60`.

Candidate: `Zeta23Arithmetic/Research/Step4Compression/S4/CommonScaleBudget.lean`.
Public roots:

1. `Data.hybrid_short_norm_with_credit`.
2. `Data.exists_hybrid_rational_scale_exact`.
3. `Data.m48_hybrid_scale_credit_bounds`.
4. `Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_served_affordable_rescaling_clearance`.
5. `Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_served_integer_rescaling_clearance`.

All five are `CANDIDATE_UNCOMPILED` at this note's creation. The file
contains complete proof candidates and no `sorry`, `admit` or new axioms.
No exact-type, kernel, closure, dependency rebuild, repeat or alternate
qualification is claimed. Original S4.05/S4.06 and the independent full-source
depth distribution remain open. The next mathematical receiver needs the
actual place-uniform surviving depth mass, not another worst-case
rank-times-annihilator estimate.
