# A smaller cost for the comparison forms

This addendum to Heights §§6–7 uses the same $D,\ell,B,B_0,r,m,k,f,H,\mathcal R,G,g_*$ and the same fit. It uses the choices exhibited inside the proofs in [New/Rows at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Rows) with the provenance recorded in Heights. The point is to retain the separate factors in the ordinary line estimate. The smaller charge in (9) is
$$
 L_{\rm tab}=30000 fmb\ell
$$
in place of $2r B_0$. This gives the reciprocal coefficient
$$
 C\le 4\cdot10^9/\ell^2. \tag{T}
$$
This further estimate is optional. It uses the explicit line-coordinate and definite kernel inputs below.

## 1. Which scalar is used

The statement of LineArithmetic supplies a nonzero scalar with a coarse norm bound. A scalar selected solely by that bound need not have the improved estimate. For each fixed lift index use the following specific witness throughout the proof of existence of the comparison forms, chosen **before** the twist. This does not change $u_\vartheta$, the prefix or its normalization.

Write $a_\tau=\#\mathrm{DetIndex}(j,\tau)$ and $A=31m\sum_\tau a_\tau$. LineCoordinates gives
$$
 a_\tau=\sum_{h<|\mathrm{BigIndex}|}\kappa^+_\tau(h)
 \le b_1+b_2+2(1+m)r^8\le2b,\qquad A\le62fmb.
$$
For the last inequality on $a_\tau$ use $b_1\le b+2N_1$, $b_2\le2xb/x_1+N_1$ and the scale separation of Gauge §1. The degree and denominator construction exists_denom_linePolyCoords gives one $s\le A$ and an integer $0<D_s\le(s^s)^3$ clearing the line polynomials. Take the three nonzero scalars $c_0,c_1,c_2$ of exists_modKernel_integral_bound in MemberKernels for the pairs of ranks
$$
 (m,3m),\qquad (j,r+9m+1),\qquad (12m-j+1,r+9m+1)
$$
of degrees $0,0,s$, respectively. The third source is the $L^+$ index. In the notation of LineArithmetic the scalar is
$$
 G^2 c_2 D_s c_0\bar c_1 c_{-}
$$
where $c_{-}$ is the negative-source conversion constant of Lib/Weil/DualPair/TwoLineTerms, exists_modKernel_neg_left. Use that identity **before** taking conjugates. It removes $c_{-}$ into the converted kernel. No estimate on arbitrary field conjugates of a complex number of modulus one is inferred from its modulus.

For precision, the finite-place input reused here is the gauge verification of LineArithmetic for this very witness. It expands the conjugate of the scaled multiplier as $G^2$ times the two maximal-level class sums on ranks $3m$ and $m$ of the product of the three scaled kernels, with the appropriate conjugations and polynomial vector $D_s\,\mathrm{linePolyCoords}$. The powers of $G$ clear the two class stabilizers. The residue data are integral away from the twist, the integral coordinate argument uses the corrected short rows, and the denominator scalar $D_s$ clears the common degree-$s$ polynomial. The integral branch of the three kernel estimates applies after the rational corrections. This is the same finite-place argument as in that file, without any further rescaling. Repeating ComparisonForms with this witness therefore retains integrality. Explicitly, if the new choice is $c'$ and the old choice is $c$, take $F'_\vartheta=\overline{c'/c}\,F_\vartheta$ and $A'=\overline{c'/c}\,A$ in the adjoint identity. The common scaling multiplies each compressed determinant by the same factor $|c'/c|^{2d}$. The adjoint scalar ratio is unchanged, as are surjectivity and the tested subspace condition. In particular this is a bound for a witness in the comparison argument, sufficient for the intrinsic ratio of lift determinants.

## 2. Ordinary estimate for this witness

All conjugates of the short rows have entries at most $g_*^4$ by short-basis transference. The coordinate bound weylNormSq_linePolyCoords_le of LineCoordinates gives
$$
 \|\sigma\,\mathrm{eval}_z(\mathrm{linePolyCoords})\|^2
 \le g_*^{9 A}
$$
whenever the $\sigma$-images of the entries of $z$ are bounded by $g_*^4$. Here the norm is the Weyl norm. If $w$ is a linear functional of dual norm at most one in this conjugate metric, contracting with $w$ thus gives an ordinary polynomial bound $D_s g_*^{9A/2}$ after clearing. More explicitly take $\sigma$ of the coefficients of the functional as the complex dual functional and pull back by $\sigma^{-1}$ before evaluation. The contraction commutes with the kernel by linearity in the polynomial. This avoids any multiplication by the number of Weyl indices.

At twist one each input rank is at most $40k$ and $s\le A\le g_*$ since $g_*\ge b^{20}$. The ordinary part of exists_modKernel_integral_bound costs $\exp(x_1) M$ times the polynomial bound, per kernel. The two constant kernels have $M=1$. The last datum is either zero or a sum of additive character values indexed by a finite general linear group, so $M$ can be taken to be the size of that group. Its log is at most $x^{40}$ by counting matrices, since the rank is below $2n_m$ and the residue ring has cardinality at most $g_*^{4f}$ by the modulus containment. When the kernel is conjugated, use the estimate for the composite automorphism. The two maximal-level log class counts are at most $x^{30}$ each and $\log G\le x^{32}$. Thus the triangle inequality and duality give log squared norm at most
$$
 6x_1+x^{50}+2\log D_s+9 A\log g_*
 \le 21000 fmb\ell
$$
for the scaled conjugate line vector, pointwise and for all ordinary conjugates. Indeed $\log\max(1,A)\le 2\ell$, so $2\log D_s\le12 A\ell$, $\log g_*\le22\ell$ and $210\cdot62=13020$. Even the weaker $\log\max(1,A)\le22\ell$ suffices. Here $x_1=e^V$ and $\ell\ge10^6 V$.

## 3. From the line to the comparison

At twist one the loss exponent in CartanIntegrality is
$$
 L_{\rm div}=\sum_\tau\left(3m\,a_\tau
       + n_s\sum_{h<n_s}\kappa^-_\tau(h)\right),
 \qquad n_s=|\mathrm{SmallIndex}|=5r-9m-1.
$$
Since $\kappa^-_\tau(h)\le2r^8$ by the row parameters,
$$
 L_{\rm div}\le6fmb+2fn_s^2r^8\le7fmb.
$$
The small hook has log at most $3Z\log\max(1,Z)$ with $Z=2fn_s^2r^8\le x^{67}$. The Cartan product in the delta forms has squared norm exactly the product of the two squared norms. The delta bound costs at most $G^2$ squared from the stabilizer. The number of input summands is the product of the member count, small class count and the maximum row-fixing class count. Its log is at most $x^{90}$. To check this, the member index consists of one $3m$ by $r+9m+1$ residue matrix, a flat class and a choice of at most $2fm r^8$ entries from $6m+1$ labels. The class counts each have log at most $x^{30}$ by the principal-level bound of Gauge §6. The residue matrix contributes at most $3m(r+9m+1)4f\log g_*$. The output class count also has log at most $x^{30}$.

Each single table entry is bounded in squared norm by the full sum of squared norms. Square the triangle inequality, sum the output classes, and include the hook, $G^2$, and the explicit coefficient $g_*^{L_{\rm div}}$. Thus for the comparison maps of §1 and every ordinary conjugate,
$$
 \begin{aligned}
 h\|F_1\zeta\|_\sigma^2
 &\le \exp\big(21000 fmb\ell+2L_{\rm div}\log g_*+x^{99}\big)
       \sum_a \|\sigma\zeta_a\|^2\\
 &\le \exp(30000 fmb\ell)\sum_a\|\sigma\zeta_a\|^2 .
 \end{aligned}
$$
The conjugate metric and the hook are exactly those in Heights §6. The proof uses the individual Cartan and delta identities and the class estimates of ComparisonForms.

## 4. Inserting the amended price

The local determinant is unchanged in its bound, since the integral hypothesis was preserved for every embedding. The ordinary eigenvalue argument of Heights gives the factor $\exp(dL_{\rm tab})$ in each lift. Its total contribution divided by $d B$ is at most
$$
 \frac{m L_{\rm tab}}B=\frac{30000m^2 b}{a\ell^2}\le\frac{120000}{\ell^2}.
$$
The remaining terms of the coefficient after Heights (9) satisfy
$$
 (1+r/k)\Gamma_*/B_0\le 3\cdot10^9/\ell^2,\qquad
 (D_*+2V_*+(2+10m/k)x^{999})/B_0\le20/\ell^3,
$$
using $r/k\le 2$, $10m\le k$, $x^{999}/B_0\le\ell^{-3}$ and $V_*/B_0\le5/\ell^3$. This proves (T). The bound is conditional on the explicit lower inputs of Heights and the kernel, line-polynomial, finite gauge and Cartan identities named above. It is an estimate on paper.
