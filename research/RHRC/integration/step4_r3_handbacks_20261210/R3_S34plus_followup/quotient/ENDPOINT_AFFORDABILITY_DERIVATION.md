# R3-03 follow-up: actual marked endpoint affordability

## Finding and qualification boundary

The R3-02 intermediate-family certificate does give an affordable actual
non-diagonal family certificate at its endpoint, relative to its retained
B051/B052 arithmetic inputs.  The generic physical quotient filtration alone
does not determine invariant factors, but those invariant factors are not
needed for this upper bound.  The actual source certificate already bounds a
determinant divisor; the missing all-place arithmetic comparison is small.

A direct comparison of the original repeated marked-fiber sum proves the
stronger bound

\[
C_\Lambda(j_p)\leq \frac{129}{L}\,
\operatorname{loss}(p)\,c,
\qquad L=D.\mathrm{logB},\quad c=\dim_{\mathbf C}D.\mathrm{Column}.
\]

This compares the raw sum itself.  It does not invoke
`Data.IsMarked.hasType_prod_markOperator_pow` or
`Data.exists_indexDvd_Bmu_divisible`.  Both names are explicitly forbidden by
the strict selected-index conditional terminal checker
`verification/step4-pr333/qualify_selected_index.py`.

The strict numerical improvement is new relative to the excluded endpoint
bound `3 * loss(p) * c`.  It still uses the R3-02 certificate, whose source
uses the retained `Data.IsMarked.hasType_markOperator`, `HasType.prod`, the
actual marked physical-integrality bridge, and `IndexDvd.sup`.  Those retained
specialist inputs are not independently reconstructed here.  No compilation,
four-channel dependency closure, forbidden-origin check, alternate proof, or
scientific admission follows from this paper derivation.

## 1. Literal source data

Use the R3-02 checkout at
`/workspace/scratch/8b10e0060ffd/repo`.  Its relevant source files are:

| Source | Used fact |
| --- | --- |
| `New/Data/AdmissibleData.lean` | The exact scale conditions, `a`, `budget`, and `m_mem` |
| `New/Data/Magnitudes.lean` | The bounds for `f`, `m`, `a`, and `c_ge` |
| `New/Exchange/CrudeModularData.lean` | `markExponent`, `IsMarked`, and `IsFullMark` |
| `New/Curve/LiveSum.lean` | The exact `loss` and `jetCeil` definitions |
| `New/Columns/JetExponentBound.lean` | `IsMarked.card_le`, `le_loss`, and full-mark existence |
| `New/Columns/MarkedPrimeType.lean` | The raw single-mark `HasType` estimate |
| `Research/Step4Compression/Continuation/M48MarkedIntermediate.lean` | The actual same-family determinant divisor and residual clearing |
| `New/Columns/SizeEstimates.lean` | `allowedLoss` and its finite-sum logarithmic bound |

The first six `New/` paths in this table are under `Zeta23Arithmetic/`, as is
the continuation module.  In particular, `allowedLoss` is in
`New/Columns/SizeEstimates.lean`, not an endgame file.

Fix a prime `p`, an original `PadicPlace p`, and a full mark `Lambda`.  Put

\[
X=D.x,\quad A=D.a,\quad m=D.m,\quad f=D.f,
\quad j=\left\lceil\frac{2mfA}{p}\right\rceil_+.
\]

Let `A_lambda = D.markExponent lambda`.  The raw expression in R3-02 is

\[
C_\Lambda(j)=
m\sum_{\lambda\in\Lambda}
\left(\frac{128 A_\lambda L}{mp}
       +\frac{j}{X^{14}}+X^{40}\right)c.
\]

This is literally the sum over the flattened list consisting of `m` copies
of `Lambda.attach.toList`.  No source dimension or translate factor has been
discarded.

## 2. Marked fibers and exact algebra

The definition is

\[
A_\lambda=A\,\#\{\tau\in D.\mathrm{tops}:
                  D.\mathrm{inducedPlace}(\tau)=\lambda\}.
\]

The fibers for distinct marked primes are disjoint.  Therefore

\[
\sum_{\lambda\in\Lambda}A_\lambda
=A\,\#\{\tau\in D.\mathrm{tops}:
                D.\mathrm{inducedPlace}(\tau)\in\Lambda\}
\leq Af.
\]

The existing elementary marked-set lemma gives `#Lambda <= f`.
The primality assumption gives `p > 0`; admissible data gives `m > 0`.
Cancellation of `m` in the first term consequently gives

\[
C_\Lambda(j)\leq
\left(\frac{128AfL}{p}
      +mf\left(\frac{j}{X^{14}}+X^{40}\right)\right)c.
\tag{1}
\]

Since the argument of the natural ceiling is nonnegative,
`j <= 2 m f A / p + 1`.  Thus the coefficient of `c` in (1) is at most

\[
\frac{Af}{p}
\left(128L
 +\frac{2m^2f}{X^{14}}
 +\frac{mp}{AX^{14}}
 +\frac{mpX^{40}}{A}\right).
\tag{2}
\]

Both (1) and (2) remain valid when the marked set is empty or the column
dimension is zero.  The proof multiplies inequalities by the nonnegative
column dimension; it never divides by that dimension.

## 3. Checking the actual scale inequalities

Set `u = D.logX`, `v = D.logX1`, `z = log L`, and `c0 = P.c`.
The stored scale assumptions include

\[
10^{12}c_0\leq z,\qquad
100z\leq u,\qquad
10^6u\leq v,\qquad
10^6v\leq L.
\]

The source proves `c0 >= 64`.  In particular `z`, `u`, and `v` are positive,
`X >= 1`, and `L >= 129` (indeed vastly larger).  The separate condition
`6 log v <= z` is not needed for this comparison.

The actual source upper bound for `f` is

\[
f\leq e^{11u+z/5+c_0}.
\]

It is **not** `f <= X^11`.  Combining the correct bound with
`m <= 2 exp(u/2)` gives

\[
m^2f\leq4e^{12u+z/5+c_0}\leq e^{14u}=X^{14}.
\tag{3}
\]

For example `log 4 < 2`, `c0 <= z / 10^12`, and `100z <= u`
make the exponent comparison in (3) immediate.  These are also a direct
instance of the existing logarithmic-size calculus.

Marked data includes `p < X1 = exp(v)`, and `a` is the roundup of `X b`.
Hence `A >= exp(L+u)` and

\[
mpX^{40}\leq2e^{40.5u+v}\leq e^{L+u}\leq A.
\tag{4}
\]

The middle inequality follows from
`log 2 + 39.5 u + v <= L`, using the displayed scale assumptions.
Since `X >= 1`, (4) also implies `mp <= A X^14`.

Consequently the three error terms in (2) are at most `2`, `1`, and `1`.
Since `L >= 4`,

\[
C_\Lambda(j)\leq
\frac{Af}{p}(128L+4)c
\leq129\frac{AfL}{p}c.
\tag{5}
\]

The exact source definition is

\[
\operatorname{loss}(p)=fL^2\frac{A}{p}
  \begin{cases}m&\text{if `IsShortPrime p`,}\\1&\text{otherwise.}\end{cases}
\]

The established `Data.le_loss` gives `f L^2 (A/p) <= loss(p)`;
on a served prime this is equality.  Multiplying by the nonnegative
`129/L` converts (5) to

\[
\boxed{C_\Lambda(j)\leq\frac{129}{L}\,
                    \operatorname{loss}(p)c.}
\tag{6}
\]

This is uniform in the original place and chosen full mark.  Since `L > 129`,
the new raw bound is less than `loss(p)c` whenever that last quantity is
positive.  No strict positivity is required in its theorem statement.

## 4. The actual non-diagonal matrix and its logarithmic price

Keep the caller's original rational `q` with

\[
\|q\|_p=\|p\|_p^{D.\mathrm{retainedScaleExponent}(p)}.
\]

Let `t` be the original finite set of translates and let every row `y_i`
belong to the actual image of `t` and `D.integralRamified` under
`(q : complex) * D.projectedPoincare`.  The endpoint `a = j` in
`Data.m48_marked_intermediate_family_matrix` supplies a natural integer
`ell` and an actual matrix `B` over `embValRing` with

\[
\ell\leq C_\Lambda(j),\qquad
\det B\mid p^{\ell\#t},\qquad
\Theta_\vartheta\left(\sum_k B_{ik}y_k\right)
\in\mathrm{integralForms}(\iota)
\]

for every permitted multifold twist, all using the same matrix.  The residual
power is `p^(j-j) = 1`, so no rank-times-residual term remains.

Define the real price, before choosing the original place or its full mark,

\[
\rho_p(t)=\frac{129}{L}\,
           \operatorname{loss}(p)c\,\#t\,\log p.
\tag{7}
\]

If `det B * d = p^(ell #t)`, then `d` is in the valuation ring and its
valuation norm is at most one.  Thus

\[
\|\iota_p(\det B)\|
\geq p^{-\ell\#t}
\geq\exp(-\rho_p(t)).
\tag{8}
\]

The factor `log p` in (7) is essential.  The result is a fixed real upper
price for a possibly place-dependent integer `ell` and matrix.  Uniformity
of that price does not assert that the same matrix or `ell` works at all
places.  Within each place, the R3-02 matrix is chosen before all permitted
twists, which is stronger than the existential order in `IndexLe`.

These are actual source determinant upper bounds, not statements about an
arbitrary optimum of `IndexLe`.  The matrix may be non-diagonal.  There is no
claim that a rowwise diagonal certificate attains (7).

## 5. Joining the original global budget

At a nonsplit prime `p`, the actual source allowance is
`allowedLoss(p) = 3 loss(p)`.  Therefore (7) equals

\[
\rho_p(t)=\frac{43}{L}\,\#t\,c\,
              \operatorname{allowedLoss}(p)\log p.
\]

Because `43/L <= 1`, it fits the original allowed prime charge.  The global
cap comparison needs only `L >= 43`; the easily available `L >= 64` suffices.
The stronger observation that the new raw bound is below one unit of loss
uses `L > 129` and is not needed for the global conclusion.  The hybrid
scale equals the retained scale on the non-unmarked branch.  On the unmarked
branch the existing actual integrality theorem supplies zero price.  Outside
the exceptional finite set the unit-scale theorem also supplies zero price.

At `p = N` use exactly one existing level charge

\[
\#t\,c\,\operatorname{allowedLoss}(N)\log N
=\#t\,c\,(4mfb)\log N.
\]

The source proves `N` is not in the nonsplit set.  Thus there is no overlap
between this level charge and (7).  The full sum is bounded by

\[
\#t\,c\sum_p\operatorname{allowedLoss}(p)\log p
\leq\#t\,c\,D.\mathrm{budget}.
\tag{9}
\]

For the original selected family, the geometric translate bound

\[
\#t\,c\leq5\,D.\mathrm{rowDim}\log(1+D.b^2)
\]

turns (9) into the literal old cap.  It consumes no `n log d` slack and does
not alter the strict cap or add a sign premise on its `delta` witness.

The matrix theorem handles every eligible finite family, including a prefix
of length

\[
n_0=\left\lceil(1-4/D.b^2)D.\mathrm{rowDim}\right\rceil_+.
\]

An independent original selected family with the existing near-span bound
has at least `n0` rows, so restriction to this prefix preserves independence,
the same `q` and `t`, membership, and every original complex-embedding norm
bound.  The price does not need a rowwise cheap-subspace-rank assumption.
This does not assert that the prefix minimizes any cost: the uniform
source-lattice certificate already suffices for it.

## 6. What remains open

The physical quotient source establishes a quotient map with an exact kernel;
it does not compute the actual physical invariant factors.  Such an exact
profile could improve this bound but is not necessary for affordability (9).
Individual translate kernels can also be compared using the actual orbit
representation, but joint translated images can have additional relations;
translation covariance does not permit deleting `#t` from the present bound.

The new source route avoids the two excluded closing endpoint declarations.
Its direct dependency route is

`raw single-mark HasType` -> `HasType.prod` ->
`R3-02 intermediate family matrix` -> `(6)` -> `(8)`.

The physical side additionally retains the B051 marked gauge and B052
deep-form/projector arithmetic through `m48_marked_physical_integral`.
The historical reconstruction boundaries of those specialist theorems remain
open.  Direct source inspection is not a substitute for checking transitive
type/value/structural/instance closure.  All new proof source is to remain
`CANDIDATE_UNCOMPILED` until the pinned fixture-first checks actually pass.

Mathematical affordability relative to retained arithmetic and independently
qualified Step-4 supply are consequently different statuses.  The former
has the source-specific derivation above.  The latter is not claimed.
