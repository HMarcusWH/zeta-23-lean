# Independent mathematical audit: the marked endpoint price

**Date:** 10 December 2026.  
**Reviewer:** R3-03 `selection_math` subtask.  
**Scope:** mathematical and direct-source audit only; no Lean process, build,
dependency-closure probe, or admission action was run.

## Verdict

**No mathematical error was found in the `129 / logB` affordability
derivation.** Relative to the literal R3-02 intermediate-family matrix
certificate and its retained B051/B052 arithmetic inputs, the argument
supplies the missing uniform real price for the actual caller family. It
does not assume a shallow-rank estimate, replace the rows, change the
rational normalization, omit a translate or column-dimension factor, or
spend the ordinary `2 n log d` gain.

The conclusion is conditional mathematical affordability, not a checked
independent Step-4 supplier. The new source is uncompiled, the R3-02 source
interface is also recorded as uncompiled, and the specialist arithmetic
provenance is retained. The direct bodies avoid the two named excluded
closing declarations. This audit does not certify their exclusion from all
transitive type, value, structural, and instance dependencies.

The proposed Lean file proves the raw estimate and a local matrix statement;
the complete global selected-index assembly is a further source task. Its
mathematical join is valid, as detailed below.

## 1. Material examined and exact identities

The working repository head observed during the audit was
`b63f79969850e710e643470197e622c661fe8b88`. The campaign baseline remains
`9f62bf89b4e86adcdfea155c2322859bed000bdd`. These identifiers are context,
not a claim that every reviewed working file was already committed there.
Paths below are relative to `/workspace/scratch/7289065f101c`.

| Reviewed file | SHA-256 |
| --- | --- |
| `followup/quotient/ENDPOINT_AFFORDABILITY_DERIVATION.md` | `a94a3222280a46c849342a2fd40b7608a615fbca66489940d8c440feda124ca8` |
| `followup/quotient/MarkedEndpointPrice.lean` | `b22052756d07c130037ae06d3002ebee051b818037fd4c433f908dbde1e264b9` |
| `repo/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48MarkedIntermediate.lean` | `28c6166c544a5f304b0e29373cc0bcad20c2005cc1051edae56985fd12d0b120` |
| `repo/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexTransfer.lean` | `e3958bbb4f2854b179d9a94c142e6ebf36fb0afd0c35d17d4ff2c971faa4e28f` |
| `repo/Zeta23Arithmetic/New/Columns/MarkedPrimeType.lean` | `23864258f05b9d6d08e2a34c0dadba1558f08eaf209f8348cdeabaef829f8e5d` |
| `repo/Zeta23Arithmetic/New/Data/Magnitudes.lean` | `9866fdd3a63cfbb2d64fd0ec0e6c6fb92e90bd98b0cb510ce449bfbff1c1bf3b` |
| `repo/Zeta23Arithmetic/New/Columns/SizeEstimates.lean` | `f7af9b356a99b28126a7aeb8485d51d670eee553d9c4a201b9bcf09e4422ae0a` |
| `repo/Zeta23Arithmetic/New/Core/ModuleIndex.lean` | `051d808072eede5f301783520ae87e0aebb37d6bce6b937634a1fafb8e7c1cf9` |

Additional definitions were checked in `AdmissibleData.lean`,
`CrudeModularData.lean`, `LiveSum.lean`, `JetExponentBound.lean`,
`M48HybridNormalization.lean`, `M48SelectedPrefix.lean`, and the explicit
forbidden-declaration list in `qualify_selected_index.py`.

## 2. The two scale comparisons really follow from the actual data

Write

\[
u=D.\log X,\quad v=D.\log X_1,\quad L=D.\log B,\quad
z=\log L,\quad c_0=P.c,\quad X=e^u,\quad A=D.a.
\]

Here `D.logB` is the stored logarithm of the scale `D.b`; it is not the
error budget. The error budget is `D.f * D.a * D.logB^3`.
`AdmissibleData.scale` and `Magnitudes.c_ge` give

\[
c_0\ge64,\quad 10^{12}c_0\le z,\quad100z\le u,
\quad10^6u\le v,\quad10^6v\le L.
\]

These imply positivity of all four logarithmic scales, `u > 4`, `X > 1`,
and `L > 129`. There is no unmentioned small-parameter case.

### The bound `m^2 f <= X^14`

The actual source gives

\[
m\le2e^{u/2}\le e^{u/2+2},\qquad
f\le e^{11u+z/5+c_0}.
\]

The factor `exp(c0) L^(1/5)` in the upper bound for `f` must be retained.
The candidate retains it through the `HasLogBound` instance. Even the
slightly weaker exponential bound for `m` gives

\[
m^2f\le e^{12u+z/5+c_0+4}\le e^{14u}=X^{14}.
\]

For an entirely explicit check of the exponent comparison, `c0 <= z` and
`z <= u/100` give `z/5+c0 <= 3u/250`; also `4 <= u`. Thus the exponent
is at most `(13+3/250)u < 14u`. This is a true instance of the source size
calculus, with ample slack. The paper's sharper `4 exp(...)` calculation
is also correct.

### The bound `m p X^40 <= A`

`IsMarked.nonsplit.1` provides `p < exp(v)` independently of the chosen
place and marked set. `roundUp_mem_Icc`, or the lower logarithmic bound for
`D.a`, gives `A >= exp(L+u)`. Therefore

\[
mpX^{40}\le e^{(81/2)u+v+2}\le e^{L+u}\le A.
\]

The needed middle comparison is `(79/2)u+v+2 <= L`. Since `2 <= u`, its
left side is at most `(81/2)u+v`, hence at most
`(1+81/(2*10^6))v < 2v <= L`. The paper's use of `log 2` gives an even
stronger estimate. No assumption `p <= X` is being made.

Since `X >= 1`, this also yields `mp <= A` and `mp <= A X^14`.
All divisions used subsequently are by strictly positive `A`, `p`, `X`,
or `L`. No division by a dimension or by a marked-set cardinality occurs.

## 3. Raw marked sum and constants

Let `c = finrank C D.Column`, `j = ceil(2 m f A / p)`, and
`A_lambda = D.markExponent lambda`. The literal R3-02 expression is

\[
C_\Lambda(j)
=m\sum_{\lambda\in\Lambda}
 \left(\frac{128 A_\lambda L}{mp}+\frac{j}{X^{14}}+X^{40}\right)c.
\]

The flattened replicated list contributes **exactly one** factor `m`.
`Data.markExponent` is `A` times a fiber of `D.inducedPlace` on `D.tops`.
These fibers are disjoint, and `D.tops` is a subset of the infinite-place
type of cardinality `f`. Consequently

\[
\sum_{\lambda\in\Lambda}A_\lambda\le Af,
\qquad |\Lambda|\le f.
\]

The second bound is also the explicit theorem `Data.IsMarked.card_le`.
There is no factor `2f`: the source's `D.Phi` is the infinite-place type,
and `D.f` is its cardinality. Cancellation of the positive `m` in the
first summand gives

\[
C_\Lambda(j)\le
\left(\frac{128AfL}{p}+mf\left(\frac{j}{X^{14}}+X^{40}\right)\right)c.
\]

The natural-ceiling estimate `j <= 2 m f A/p + 1` is applicable because
its argument is nonnegative. Substitution and exact algebra give

\[
C_\Lambda(j)\le\frac{Af}{p}
\left(128L+\frac{2m^2f}{X^{14}}+
\frac{mp}{AX^{14}}+\frac{mpX^{40}}{A}\right)c.
\]

The three error terms are respectively at most `2`, `1`, and `1`.
Since `L >= 4`, `128L+4 <= 129L`. Finally `Data.le_loss` says

\[
fL^2 A/p\le\operatorname{loss}(p),
\]

with equality at a served prime. Multiplication by `129/L >= 0` proves

\[
\boxed{C_\Lambda(j)\le(129/L)\operatorname{loss}(p)c.}
\]

The proof remains valid for an empty marked set, zero column dimension,
and zero caller-family size. A full mark is needed for the physical
matrix application, but not for this raw estimate.

## 4. The actual matrix, residual power, and quantifiers

`HasType.prod` in `New/Core/ModuleIndex.lean` bounds a determinant
divisor by the **sum** of the single-operator exponents. It does not
multiply that charge by the number of caller rows. The new R3-02 body
uses the raw single-mark `IsMarked.hasType_markOperator` at the common
truncation, followed by the actual physical bridge and `IndexDvd.sup`.

For fixed `p`, original place `iota`, full mark `Lambda`, and the caller's
rational `q` with the retained local exponent, the matrix interface gives

\[
\exists\ell\in\mathbb N,\quad \ell\le C_\Lambda(j),\qquad
\forall t,n,y,\;\mathrm{eligible}(t,y)\Longrightarrow
\exists B,\quad \det B\mid p^{\ell|t|},
\]

with all permitted twists cleared by that same `B` at that place. Its
general residual factor is `p^(j-a)`. At the endpoint `a=j` this is exactly
one; there is no remaining `n(j-a)` determinant charge.

`IndexDvd.sup` explains the full `|t|` factor. It combines source-image
lattices using the actual linear maps for every translate in `t`.
Translation covariance would not justify dropping that factor. Neither
the proposed theorem nor this argument drops it.

In the valuation ring, divisibility `det B * d = p^k` and `norm(d) <= 1`
give `norm(det B) >= p^(-k)`. The direction of this inequality is correct.
With `k=ell |t|` and `log p >= 0`, the source bound therefore gives

\[
\|\iota_p(\det B)\|\ge\exp(-\rho_p(t)),\qquad
\rho_p(t)=(129/L)\operatorname{loss}(p)c|t|\log p.
\]

The real price is independent of `iota`, `Lambda`, and the twist. The
integer `ell` and matrix may depend on the place and full mark, as the
required `IndexLe` quantifier order allows. Within a fixed place the
matrix is chosen before all permitted twists, which is stronger than
needed. The factor `log p` is present and indispensable.

Full marks are available at the served primes where this certificate is
used, by `Data.exists_isMarked`, separately at every original place.
For `p` in the non-level exceptional set, the hybrid exponent is the
retained exponent because that set excludes the unmarked-scale branch.
Thus the same original `q` satisfies the local matrix hypothesis. No
per-prime or per-place choice of a new row family occurs.

## 5. The global cap and original short carrier

At a nonsplit prime, `allowedLoss(p)=3 loss(p)`, so

\[
\rho_p(t)=(43/L)|t|c\operatorname{allowedLoss}(p)\log p
\le |t|c\operatorname{allowedLoss}(p)\log p.
\]

Only `L >= 43` is needed for this comparison. All quantities multiplied
are nonnegative. The stronger fact `L > 129`, which places the raw cost
below one unit of loss when that unit is positive, is not required for
affordability.

The source proves `N` is not nonsplit. The level Fourier preimage is
therefore charged once, separately, at

\[
L_N(t)=|t|c\operatorname{allowedLoss}(N)\log N
=|t|c(4mfb)\log N.
\]

For the finite set consisting of `N` and the non-level exceptional
primes, `sum_allowedLoss_mul_log_le` gives

\[
L_N(t)+\sum_{p\in\mathcal E\setminus\{N\}}\rho_p(t)
\le |t|c\,D.\mathrm{budget}
\le5D.\mathrm{rowDim}\log(1+D.b^2)D.\mathrm{budget}.
\]

The last step is precisely the selected witness's original translate
count. It is not a bound in which `|t|c` was silently replaced by `n`.
Unmarked-scale primes use the existing actual identity-clearing theorem;
outside the exceptional set the existing unit-scale argument supplies
zero price. The exceptional-place receiver therefore supplies the
finite-set quantifier required in `IndexLe`. A derived nonnegative cost
does not add a sign premise to the original existential `delta` target.

The endpoint matrix statement is universal in eligible caller rows. In
particular it applies to the **same fixed** `n0` independent subfamily of
the bounded multiplier pool in `SHORT_CORE_MULTIPLIER_FILTRATION.md`.
Those rows already have the original `q`, `t`, integral source membership,
and ordinary norm bound. The matrix is a local clearing certificate for
that fixed family; it does not replace the ordinary short family with
potentially long linear combinations. The original `-2 n log d` gain is
therefore preserved without being spent in the prime-cost calculation.

## 6. Excluded endpoints, retained arithmetic, and status

The direct new route is

`IsMarked.hasType_markOperator` -> `HasType.prod` ->
`m48_marked_intermediate_family_matrix` -> new raw arithmetic comparison ->
new logarithmic matrix price -> the existing exceptional-place receiver.

Inspection of the relevant bodies found no call to
`Data.IsMarked.hasType_prod_markOperator_pow` or
`Data.exists_indexDvd_Bmu_divisible`, the two explicitly forbidden closing
declarations. The new comparison is stronger than the old `3 loss c`
endpoint bound and derives it from the literal raw fibers and actual scale
inequalities. It is not an assumption of that old bound under another name.

The proof still retains the specialist single-mark type estimate, the
marked and jet gauge bounds, the actual seesaw/projector physical bridge,
and the level Fourier certificate. Their provenance and independent
qualification obligations remain. In particular, proving the inexpensive
final comparison does not reconstruct the difficult B051/B052 arithmetic.
Imported modules also contain other declarations: only a complete
dependency audit can certify the final forbidden-origin policy.

No concrete mathematical correction is requested. The remaining caveats
are qualification and scope: candidate elaboration has not been tested,
the full selected-index assembly is not present in the two-theorem local
file reviewed here, and no independent supplier or original frozen unit
is discharged by this paper audit. The comparison does remove the need
for an additional rowwise shallow-depth distribution estimate **for this
non-diagonal upper-bound route**, conditional on the retained inputs.

