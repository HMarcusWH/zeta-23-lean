# Petersson unfolding and the level-pair estimate

**S3 · 12 December 2026 · paper derivation on the selected tower**

This supplies the inner-product identity and the summation over pairs used in [Orbital §§1–2](../study/continuation/Orbital.md). The input list below is essential. The proof does not invoke the source conclusions `petersson_poincare`, `amplitudeAbs_lt_top_and_cut_le`, `energy_sub_cut_le`, `energy_le_of_level_pairs` or `energy_le_of_level_lt`. It does use lower-level facts specified here from the [pinned Filling directory](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling). The compact-source definitions are adapted from Alpöge / Claude / Anthropic.

Write $r=k+2n-1$, $n=\varrho+1$, $f$ for the number of complex places, $H_I$ for the number of Bessel coordinates, $A$ for the number of classes and $\nu$ for the unipotent covolume. We use $D_0,D_1,\tau,\Delta$ of [Mass](Mass.md), including $D_1=|\bar S| A H_I$, $\tau=b^{kf/4}$, $\Delta=2\tau^2(b/g)^{kf}$. In particular $\Delta\le1$, $\tau^{18}\Delta D_0\le D_1$, $H_I\le b^{2kf}$, $g\le b^{23}$. The inequalities below are eventual on that rebase, where $n=O(\sqrt x)$, $k\asymp x^5$ and $b\to\infty$.

## 1. Absolute convergence and truncation

For a fixed class $c$ and reduction $s$, the terms over $(c,s,c')$ are rational $\gamma$ with $h_c^{-1}\gamma_f h_{c'}\in K$ of reduction $s$. Let $W$ denote the tensor of the local Bessel functions and $W^\flat$ its cut. Use the following inputs.

* [BesselSystem, IsCutPair](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/BesselSystem.lean#L90-L107) supplies finite measures $m_v$ and left unipotent invariant majorants $A_v$. Both local norms are at most $A_v$. Wherever the two functions differ both are at most $b^{-3r^3 f} A_v$. Also $A_v(z)\le m_v\{t:z t\in\mathrm{InCut}\}$ and $m_v(1)\int A_v\le b^{2r^3}|I_v|$, with the integral on the real unipotent quotient and $m_v(1)$ denoting total mass.
* Use the nonnegative cutoff $\beta_c$ with unit sum under the class unipotent lattice, the quotient disintegration with that lattice of covolume $\nu$, and [BoxPartition, lines 514–571](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/BoxPartition.lean#L514-L571). Specifically a point in the simultaneous cut can be moved into the box by the class unipotent lattice. The weighted count of distinct pairs $(c',\gamma)$ admitting such representatives at a common real point is bounded by $b^{6n^2 e}$, with the original cutoff evaluated at another common point, when the moved frames differ in a real subspace of dimension $e$.

Put $M(y)=\prod_v A_v(y_v)$ and $m=\prod_v m_v$. For fixed $y,t$ apply the count at point $yt$ with cutoff point $y$ to pairs for which $\gamma^{-1}yt$ lies in the simultaneous cut. The boxed representative is $\gamma u^{-1}$ when $u\gamma^{-1}yt$ is boxed. Right multiplication by that class unipotent preserves the term condition. The full ambient frame space has dimension $2rnf$ since there are $n$ vectors of complex length $r$ at each place. Tonelli and the local majorization give
$$
 \sum_{c',\gamma}\beta_{c'}(\gamma^{-1}y)M(\gamma^{-1}y)
 \le b^{12n^3rf}m(1).
$$
Multiplying by $\beta_c(y)M(y)$ and integrating bounds the resulting sum by
$\nu b^{(12n^3r+2r^3)f} H_I$. Indeed integration over each unipotent orbit of the cutoff gives $\nu$ by the unit partition, followed by product integration on the quotients. This proves absolute convergence for every restricted collection of terms.

If two tensor kernels $W(y)\otimes W(\gamma^{-1}y)^*$ and their cut versions differ, at least one place at one of the two arguments has unequal local factors. Both tensor norms gain the local factor $b^{-3r^3f}$ there. Consequently the sum over $c',\gamma$ of integrated absolute differences with both cutoffs is at most
$$
 2\nu b^{(12n^3r-r^3+2k)f}\le (\nu/2)b^{-k^3 f}.
$$
Here $r^3-k^3\ge3(2n-1)k^2$ dominates $12n^3r+2k+2$. Squaring after summing each row, summing over $c,s$ and dividing by $\nu^2$ costs at most $A|G|b^{-2k^3f}/4\le b^{-30}D_1$ because $|G|\le g^{r^2 f}$. This proves the claimed cut error uniformly for any term restriction and any subset of reductions.

## 2. Unfolding with the chosen level and metric

Use the fitted coordinates of [PoincareSeries, lines 30–130](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/PoincareSeries.lean#L30-L130). In these coordinates the real variable $y$ uses the measure-preserving frame identification, and the finite variable is $z=\eta f_0(g_f)$, where $f_0$ is the fitted finite isomorphism and the notation includes the embedding of $\eta$. Push forward the original finite Haar measure. Its principal subgroup $K_1=\ker(K\to G)$ has mass $v=\mathrm{vol}(K(g))$ by the stated fitted congruence identification. Rational translation acts by $(y,z)\mapsto(\gamma_\infty y,\gamma_f z)$ and translation at the finite right by a lift of $s$ acts by $z\mapsto z k_s$ with $k_s\in K$ of reduction $s$. These are the only coordinate facts needed. Quotient measure uses the same Haar measure and counting measure on the discrete rational group.

For $a=(c,i)$ let
$$
 p_a(y,z)=\beta_c(y)W_i(y)\mathbf1_{h_c K_1}(z),\qquad
 Q_a(g)=\sum_{\gamma}p_a(\gamma g).
$$
The sum of absolute values is uniformly bounded. If a term is supported, choose one such $\gamma_0$ and use $g'=\gamma_0g$. Then $z'\in h_c K_1$. Reindex other terms by $\gamma\gamma_0^{-1}=\delta^{-1}$, so $\delta$ lies over $(c,1,c)$. The first bound of §1 at $y'$ applies. Also $p_a$ is integrable by the cutoff integral of $M$ and the finite mass $v$. Thus the absolute periodization is integrable on the quotient by Tonelli on a fundamental domain, and boundedness gives square integrability. This construction needs no identification of the image with a theta lift.

With inner product linear in the second variable and $U_s$ right translation, unfold the unshifted factor first. Absolute integrability of the product with the translated absolute periodization justifies every exchange. Invert the second summation index to obtain
$$
 \langle U_s Q_{a'},Q_a\rangle
 =\sum_\gamma\int p_a(y,z)
    \overline{p_{a'}(\gamma_\infty^{-1}y,\gamma_f^{-1}z k_s)}\,dy\,dz.
$$
Write $z=h_c u$, $u\in K_1$. The second finite condition is
$(h_c^{-1}\gamma_f h_{c'})^{-1}u k_s\in K_1$.
It holds for every $u$ exactly when the term position belongs to $K$ with reduction $s$, and for none otherwise. Therefore
$$
 \langle U_s Q_{a'},Q_a\rangle
 =v\sum_{\gamma\text{ over }(c,s,c')}\int
 \beta_c(y)\beta_{c'}(\gamma^{-1}y)W_i(y)
 \overline{W_{i'}(\gamma^{-1}y)}\,dy .
$$
There is one finite volume factor. On dividing each column by $\sqrt{v\nu}$ this gives precisely the amplitude matrix divided by $\nu$, with reduction $s$ and the indicated index order.

## 3. Level pairs

For cut amplitudes take a stable set at level $0\le j\le n$, a reduction set $\Omega$ fixing norm at least $X\ge1$, and retained links $\mathcal R$. Use the hypotheses of Orbital §2 with budget $H\ge D_1$. Put $h=(j-\varrho)_+$, $m=\min(j,\varrho)$, $D_j'=D_0$ if $h=1$ and $D_j'=\tau^{13-32j}D_1$ otherwise. Write $M_t=M_0(2\tau^2)^t$ for the count weights of CrudeBoundDefs. These are the lower inputs from the pinned directory.

* [BlockBound lines 374–381](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/BlockBound.lean#L374-L381) bounds each normalized single-link block norm by a sum over agreeing near representatives of $a_1=\tau^2\sqrt{D_j'/(M_0 g^{2mkf}G_1^{k+1})}$, with $G_1$ the class gauge. Stability survives restricting to a link by its unipotent invariance.
* For two such representatives over the same classes and reduction, let $L$ be the common-link lattice discriminant, $t$ its space's codimension in dimension $k$, and $o_i,d_i$ the frame and saturation indices. These are positive, with the indices at least one. [LinkPairing lines 242–298](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/LinkPairing.lean#L242-L298) gives an integer $i\ge0$ with $t\le i+h$, $i=0$ only for equal links, and
$$
 G_1G_2\ge(g/2)^{2if}X_*^2 L^2 o_1o_2d_1d_2,
 \qquad X_*=X\text{ if }h=1,\ i=0,\text{ and }1\text{ otherwise}.
$$
* By [BlockBound lines 237–242](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/BlockBound.lean#L237-L242), the ordered weights $w_{12}=M_t^{-1} L^{-k-1}g^{-2mkf}(o_1 d_2)^{-k}$ sum to at most $2\tau^2$ over all class pairs and eligible ordered representatives. The factor $g^{2mf}$ in the index comes from $m$ copies of the integral lattice over the degree-$2f$ field.

For every pair except an equal retained link, divide the class-size product by the geometric mean of the two orientations. The displayed invariant gives
$$
 \frac{a_1a_2}{\sqrt{w_{12}w_{21}}}
 \le \tau^4 D_j'(2\tau^2)^t(2/g)^{if(k+1)}X_*^{-k}
 \le \tau^4 D_j'(2\tau^2)^h\Delta^i X_*^{-k}.
$$
The discarded extra factors are $X_*^{-1}(o_1o_2d_1d_2)^{-1/2}\le1$. For the second inequality use $(2/g)^{k+1}\le (b/g)^k$.

The last expression is at most $H/\tau^3$. At $j=0$ the existence of the pair implies $H\ge\tau^{20}D_1$, and for $1\le j\le\varrho$ use $\tau^{17-32j}D_1$. At top level with $i>0$ use $2\tau^6\Delta D_0\le2\tau^{-12}D_1$. At top level with $i=0$ the common link was omitted, so $H\ge\tau^{12}D_0/X^k$ applies and $2\tau^6D_0/X^k\le2H/\tau^6$.

Expand the squared norm after grouping by link. Keep the sum of squared norms on the retained diagonal exactly. Bound each remaining inner product by the product of its block norms. Each ordered representative pair specifies its reduction and its links uniquely, hence enters at most once. The geometric mean is at most the arithmetic mean, so the total additional cost is at most $2H/\tau$. The expansion is justified by §1, or by first restricting to finitely many links. Since $2/\tau\le b^{-30}4^{-n}$ on the rebase, this proves the stated pair bound with error $Hb^{-30}4^{j-n}$.

For the lower levels use the source's character cancellation and classification in CrudeEnergy lines 32–94 and the stability of each level. If every compatible term has some level below $l\le n$, split out level $l-1$ and keep no links on it. At $l=0$ the amplitude vanishes by character cancellation. The triangle inequality squared with factor 2 on both pieces gives inductively the bound $Hb^{-30}4^{l-n}$. At the top split instead by nonzero discriminant, using the last-level characterization. Combining the top, lower, and cut-difference estimates by the triangle inequality gives Orbital (2), with no increase of the coefficient on the retained link norm.

**Boundary.** The proof derives the unfolding, cut loss and passage from single-link estimates to the level-pair bound. It takes the fitted coordinate identifications, local Bessel majorants, cutoff partition and frame count, classification, local single-link Schur estimate, geometric link invariant and global pair-weight count as inputs. Neither the packet computation nor the lattice sieve by itself proves those inputs. No assertion of Lean qualification is made.
