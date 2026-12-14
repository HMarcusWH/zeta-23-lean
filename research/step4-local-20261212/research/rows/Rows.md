# Positive rows from the definite space

Fix admissible data at [the audited revision](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic). We retain the form equivalences, principal level action, Green idempotents and good-form transfer in the attributed Alpöge / Claude / Anthropic construction. The positivity proof uses no image filling, orbital energy estimate or spread of the Poincaré columns. It also bounds the error in replacing the full trace by a product of local traces.

## 1. Statement

Use $x=e^X$, $b=e^\ell$, $f$ for the number of infinite places, $r$ for the row rank, $M_\omega$ for the forbidden root order, $q_i=g_i$ for the two chosen primes. From `New/Data/AdmissibleData`, the bounds in `Data/Magnitudes` and the chosen-place construction we use

$$
 \log\ell\ge 10^{12}P.c,\quad 100\log\ell\le X\le 10^{-12}\ell,\quad
 x^5\le r\le 3x^5,\quad
 x^{11}\le f\le e^{P.c}x^{11}\ell^{1/5}.
$$

In particular $r,f\le b^{1/100}$, $M_\omega\le b^{1/9}$ and $b^{10}\le q_i\le b^{11}$. The congruence $q_i\equiv1\bmod N_1d$ ensures complete splitting since the field embeds in the indicated cyclotomic field. There are $f$ chosen places in each of the two sets $W_i$, one per conjugate pair. Set

$$
 G_i=\prod_{w\in W_i}\mathrm{GL}_r(k_w),\quad G=G_0\times G_1,\quad
 M=|G|\cdot\mathrm{besselDegree}\cdot\operatorname{mass}(E,r).
$$

Write $e_i^+$ for the good idempotent on side $i$, and $p_i$ for the coefficient at the identity of $1-e_i^+$ there, i.e. the **bad** share. Thus the repo's combined idempotent $e_0$ in `Seesaw/IndexTypes` is $e_0^+ e_1^+$. With $D=\mathrm{rowDim}$ one has

$$
 p_i\le b^{-8}/2,\qquad
 0<(1-b^{-8})M\le D\le M,\qquad
 \left|\frac{D}{M}-(1-p_0)(1-p_1)\right|
 \le 4(2/r)^{2f-1}. \tag{1}
$$

The first estimate is useful separately in the finite conjugation average of the coverage proof. The last estimate quantifies the only correlation left by the level group action.

## 2. A free action on every proper subproduct

Use the standard definite space $W_m$ and its principal forms $V$ before taking good types. The level is the kernel $K$ in the full integral compact $K_f$ of the reduction onto $G$. This uses the split reduction and principal representation of `Trace/GoodIdempotent`. On any proper subproduct of the $2f$ factors, the right action on rational double cosets at level $K$ is free.

Indeed suppose a lift $h\in K_f$ fixes the class of $g$. Then some rational unitary element $\gamma$ satisfies $g^{-1}\gamma g\in hK$ (inverting the group element if needed). The group of rational points in $g K_f g^{-1}$ is finite. Each entry has denominators bounded by a fixed fractional ideal since the compact imposes these bounds at the finite places. All archimedean conjugates are bounded by definiteness. A bounded set in the Minkowski embedding contains only finitely many points of this lattice. Thus $\gamma$ is torsion. At an omitted chosen place the local conjugate lies in $1+q_i M_r(\mathbf Z_{q_i})$. This group has no nonidentity torsion. A matrix $1+q_i^a B$, $a\ge1$ with $B$ nonzero modulo $q_i$, preserves this depth under any positive power prime to $q_i$, and its $q_i$-th power has depth precisely $a+1$, by the binomial theorem and oddness. Hence $\gamma=1$ locally and then rationally, giving $h\in K$. The same argument gives trivial rational stabilizers at $K$.

By the algebraic form equivalence and right translation law in `Lib/Adelic/CuspForms/AlgebraicForms`, each coset contributes a full coefficient space of dimension $d_\infty$. Trivial stabilizers are essential here. On any free orbit, transport a basis at one coset by the subproduct. This exhibits copies of its regular representation. Every operator from its group algebra has normalized trace on $V$ equal to its identity coefficient.

For clarity, the mass calculation before projection is

$$
 \dim V=d_\infty\,\#\{\text{classes at } K\}
 = d_\infty [K_f:K]\operatorname{mass}(E,r)=M>0.
$$

Use the level dimension formula with trivial stabilizers, the change of class sum by relative index, and the standard definite class sum. The exact factors are those in `Filling/RowDimension` before the inequality on the submodule. The identity $d_\infty=\mathrm{besselDegree}$ follows from the parameter order, `IsHCParam.prod_formalDegree` and the weight degree formula with the matched Bessel parameters. Positivity also follows from the identity class and the nonzero coefficient representation. `Data.finrank_rows_eq_finrank_goodForms` at $j=m$ transfers the dimension of $e_0^+e_1^+ V$ to $D$. This is a retained trace comparison at the identity, independent of row positivity.

## 3. Count the labels

Work at one place with residue field size $q$. Let $A$ be the sum of the central orthogonal Green idempotents of monic squarefree degree-$r$ polynomials with nonzero constant and no root satisfying $z^{M_\omega}=1$ in the residue field. Let $P$ sum the primitive irreducible labels, and $B=A-P$. A primitive element of $\mathbf F_{q^r}^\times$ has exact field degree $r>1$, so $P\le A$. Write $\tau$ for normalized regular trace. By `Lib/LocalGL/Green/LabelIdempotents` and `labelChar_degree_bounds` each permitted label contributes at least $(1-r/q)/q^r$.

A specified root costs $q^{r-1}$ choices. A square factor of degree $2h$ from squaring a monic degree-$h$ polynomial costs at most $q^{r-h}$ choices after summing over that polynomial. A union bound over $1\le h\le r/2$, the zero root and the forbidden roots therefore gives

$$
 \tau(1-A)\le \epsilon=(1+M_\omega+2r)/q.
$$

The primitive labels number $\varphi(q^r-1)/r$ by the orbits of Frobenius. If $n$ has $s$ distinct prime divisors, the $j$-th smallest is at least $j+1$, so $\varphi(n)/n\ge1/(1+s)\ge1/(1+\log_2 n)$. The lower degree estimate, $r/q\le1/2$ and $1-q^{-r}\ge1/2$ give

$$
 \tau(P)\ge \lambda=\frac{1}{4r(1+r\log_2 q)} .
$$

For the complementary bound count the labels of $B$ directly. At most $q^r/r$ additional monics are removed. Applying the same **lower** degree estimate to the remainder gives $\tau(1-B)\le\epsilon+1/r\le2/r$. This avoids requiring an upper degree estimate on a single primitive label.

On side $i$ the exact tuple condition is $e_i^+=\bigotimes A_w-\bigotimes B_w$. Consequently

$$
 p_i\le f\epsilon_i+(1-\lambda_i)^f\le f\epsilon_i+e^{-f\lambda_i}.
$$

Here $\log_2 q_i\le16\ell$, hence $f\lambda_i\ge x/(612\ell)\ge9\ell$ since $x\ge\ell^{100}$. Also $f\epsilon_i\le4b^{1/100+1/9-10}\le b^{-9}$. The sum is at most $b^{-8}/2$.

## 4. Dimension and joint trace

Each of the two sides is a proper subproduct. Thus the ranks of the bad projections in $V$ are exactly $Mp_i$. The projections commute, and intersecting their kernels loses at most the sum of these ranks. This proves positivity and both dimension bounds in (1).

Let $\sigma$ be normalized trace in $V$ and $\tau_G$ normalized regular trace. Expand the two differences of tensor products in $e_0^+e_1^+$ into four signed terms. Each term is $\bigotimes_w C_w$ with $C_w=A_w$ or $B_w$. Expand $C_w=1-(1-C_w)$. In $\sigma-\tau_G$ every proper support cancels exactly by §2. The remaining unsigned product of the $2f$ complementary projections is dominated by the product omitting any one of them. The latter has both normalized traces equal and at most $(2/r)^{2f-1}$. Thus the difference for one tensor product is bounded in absolute value by this same number. Sum the four bounds and use $\tau_G(e_0^+e_1^+)=(1-p_0)(1-p_1)$. This proves (1).

Exact proper marginals alone do not prove exact joint independence. For example, on uniform even parity bit strings every proper marginal is uniform but the all-zero event has twice its independent probability. The accompanying tests include this case.
