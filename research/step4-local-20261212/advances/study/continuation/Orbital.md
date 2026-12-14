# S3 on the actual arithmetic datum

## Result and dependencies

Fix any $\mathcal D\in\mathrm{Data}(P)$ at [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic). This includes the data after changing logX₁ and rebuilding the scale proof. All spaces, projections, primes, estimates and sums below are formed anew on that **same** datum. Write F for New/Filling, N for New and L for Lib under Zeta23Arithmetic. The retained arithmetic is the Alpöge / Claude / Anthropic source via lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0. The comparison points are F/Moments and Research/Step4Compression/Continuation/M33–M35 and M42–M43.

This paper derives the input of Join §1, first bullet, from the lower-level lemmas specified below. In particular no moment lemma in F/Moments, no spread or M42 theorem, no ordered-chain candidate, no global word bound and no prime-error or RH endpoint is an input. The large arithmetic dependencies include the admissibility and mass estimates, Petersson unfolding, cut level-pair estimates, finite block bound and global sieve. The physical result also uses the retained Rallis identity, triangle descent and level equivariance. These dependencies still require source qualification for any independent proof. Nothing here certifies an independent reconstruction of all those lemmas or a Lean build.

Let $C$ be the dimension of all columns, $D$ the dimension of the good rows, $P_s$ the Petersson orthogonal projection onto the actual ramified projected range and $\widehat P_s$ the corresponding projection for the distinguished $\Theta_1$ metric. A bar denotes uniform averaging. We obtain $C,D>0$ and, counting multiplicities,

$$
 \#\{\lambda(\bar P)<\alpha C/D\}
 \le \frac{2.00001}{(1-\alpha)^2}\,\frac{D}{b^6},
 \qquad 0<\alpha<1. \tag{1}
$$

The same bound holds for $\overline{\widehat P}$ at threshold $.99\alpha C/D$. In particular the Petersson estimate loses at most $20001D/b^6$ at $.99 C/D$. The physical estimate loses less than $9D/b^6$ at $C/(4D)$ and gives the full physical isotypic certificate in S3/Targets. The direct certificate in S34/JointDefinitions needs only §§1–5.

## 1. Normalization, rows and ramification

Write $S=\mathcal D.\mathrm{filling}$, $n=\varrho+1$, $k=|\kappa|$, $r=k+2n-1$, $f$ for the number of infinite places and $q_i$ for the two level primes. Set $g=q_0q_1$, $G_i=\prod_{w\in W_i}\mathrm{GL}_r(\mathbf F_{q_i})$ where $W_i$ consists of the $f$ chosen places above $q_i$, and $G=G_0\times G_1$. Here and below residue fields can be left unlabelled up to their specified orders. Reindexing by pairing $(i,w)$ gives exactly the group of $\mathcal D$. From F/Setup, F/FillingAdmissible and the scale inequalities used in F/FillingTheorem,

$$
 b\ge1000,\quad 2000n\le k\le f\le b/1000,\quad
 b^{10}\le q_i\le b^{11},\quad N-1\ge b^9,\quad
 10^{10}n^4+1\le k.
$$

Put $\nu=S.\mathrm{unipCovolume}$, $d_\infty=S.\mathrm{besselDegree}$, $M=|G|d_\infty\operatorname{mass}(E,r)>0$. Use $\mathcal B$ for the rational Bessel subgroup and $B$ for the finite image of its integral local points. Define

$$
 D_0=|G|C^2/M,\quad D_1=|B|C,\quad
 \tau=b^{kf/4},\quad \Delta=2\tau^2(b/g)^{kf}.
$$

These are mainEnergy, besselEnergy, tailScale and codimFactor. Admissibility gives $\tau^{44}D_1\le D_0$ and $\tau^{18}\Delta D_0\le D_1$. The row comparison $D\le M$ follows by N/Trace/GoodFormTransfer from equality of dimensions with the good subspace on the definite form. Dropping the good projector, the level dimension is the product of the weight dimension and the class number. Trivial class stabilizers convert this number into mass times level index $|G|$. The Harish-Chandra degree product gives $d_\infty$ as in F/RowDimension. This comparison never divides by $D$.

Use the Euclidean space indexed by class and Bessel coordinate $X$ of F/ColumnCoords. Its dimension $C>0$ follows from the identity class and nonempty Bessel indices. Let $Q$ be the unscaled coordinate Poincaré map, $U_s$ the unitary principal representation and $L=Q/\sqrt{\operatorname{vol}(K(g))\nu}$. For a rational term set $T$, write $A_T(s)$ for the matrix of amplitudeSum divided by $\nu$. Put $A=A_{\rm all}$. With the source convention linear in the second variable, F/PoincareSeries, petersson_poincare, gives

$$
 A(s)_{xy}=\langle U_sLe_y,Le_x\rangle,\qquad
 A(s)=\overline{L^*U_sL}.
$$

The overline on a matrix in this identity is complex conjugation. In particular $E(s)=\|A(s)\|_{\rm HS}^2\ge0$. If $V_s=U_sLL^*U_s^*$, cyclicity gives $\langle V_a,V_b\rangle_{\rm HS}=E(a^{-1}b)$. Thus $E$ has positive type and $\sum_s E(s)=|G|\|\bar V\|_{\rm HS}^2$.

Let $e_i$ be the complement of the sum of the good tuple idempotents at $q_i$. They are self-adjoint central projections. In N/Trace/BadShare, bad_share_le, take $L_0=9\log b$ and $\epsilon_i=(1+P.M_\omega(\mathcal D.s)+2r)/q_i$. The data size estimates used at F/FillingTheorem give $1<r<q_i$, $\epsilon_i\le1$, $2r(2r\log q_i+1)L_0\le f$ and

$$
 p_i:= e_i(1)=\sum_{t\in G_i}|e_i(t)|^2
 \le f\epsilon_i+b^{-9}\le b^{-8}/2.
$$

The equality is the coefficient at the identity of $e_i^*e_i=e_i$. Expanding both products of tuple idempotents and reindexing shows $R=U((1-e_0)(1-e_1))$ is exactly the arithmetic good projection. It commutes with $U_s$ and has range the rows.

Let $J$ be the orthogonal projection in $X$ onto the coordinate image of the ramified columns. The product defining ramifyingOp has $f$ factors $1-z_w$. Each kernel has dimension at most $C/(N-1)$ by N/Columns/ChainValuation, finrank_ker_one_sub_centralGen_le. Indeed the enlarged level fixing the central generator has relative index at least $N-1$, with class stabilizers still trivial. Subadditivity of nullity gives

$$
 \operatorname{codim}JX\le fC/(N-1)\le .001 b^{-8}C.
$$

By F/FillingTheorem, definition of poincare, N/Seesaw/BesselGeneric, goodProjTranslate, and N/Endgame/ShortAndEnough, scaledInclusion and projectedPoincare, the actual image is $\operatorname{im}B_s$ for $B_s=RU_sLJ$. Indeed the discarded factors are the nonzero seesaw scalar, group order and the positive normalization of $Q$. The actual coordinate map includes translation by latticeScale at zero followed by the class coordinate equivalence of filling_fits in N/Seesaw/BesselGeneric. It only has to be bijective. In particular $\operatorname{im}B_s=U_s\operatorname{im}B_1$.

## 2. Keeping the separate cut errors

We use F/CrudeEnergy, energy_le_of_level_pairs and energy_le_of_level_lt, and F/SchurTest, energy_sub_cut_le. Here is the precise combination needed. Suppose a stable term set $T$ and a group set $\Omega$ are given. Every element of $\Omega$ fixes frame vectors at primes of product of norms at least $X_0\ge1$ in the sense of F/CrudeBoundDefs, FixesNormAtLeast. Choose $H\ge D_1$, with $H\ge\tau^{20}D_1$ if a normal-form-zero term occurs over $\Omega$. If the set $\mathcal L$ of retained links omits any link, require $H\ge\tau^{12}D_0/X_0^k$. Let the cut linkEnergy for the nonzero discriminant terms and these links be bounded by $w\nu^2$. Then

$$
 \left(\sum_{s\in\Omega}\|A_T(s)\|_{\rm HS}^2\right)^{1/2}
 \le \sqrt w+3b^{-15}\sqrt H. \tag{2}
$$

Indeed the nonzero discriminant cut terms have last level and squared norm at most $w+b^{-30}H$. In the complementary cut set, character-compatible terms have strictly lower level by CharsAgree.exists_hasLevel and hasLevel_last. This gives squared norm at most $b^{-30}H$. Both sets are stable by discriminant invariance. The full minus cut error costs $b^{-30}D_1$. Apply the Hilbert-space triangle inequality to the three matrices over all $s$ at once. The $w$ term is never multiplied by a fixed Young inequality loss.

Take $T=\mathcal B^c$ and $\Omega_i=\{s:s_i\in\operatorname{pr}_i B\}$. Every $s\in\Omega_i$ fixes the first frame vector on **both** sides of each chosen pair, because the Bessel element is unitriangular on that frame at both conjugate places. The conjugate reduction is the inverse adjoint in the split Gram matrix. Thus $X_0=q_i^{2f}$. With $j=1-i$,

$$
 \frac{\tau^{12}/X_0^k}{\tau^{18}\Delta}
 =\frac12\left(\frac{q_j}{b^3q_i}\right)^{kf}\le1.
$$

A normal-form-zero term would give common flag vectors with leading coefficients $\zeta,1$ at every index and $\zeta\bar\zeta=1$. At the first index this says $\gamma e_1=\zeta e_1$. Passing to termPosition preserves that diagonal entry since the class changes fix the frame and the two basis scalings cancel. Integrality makes $\zeta$ integral and reduction gives $\zeta\equiv1$ at every chosen place above $q_i$. If nonzero, $\zeta-1$ has absolute norm at least $q_i^f$ and at most $2^{2f}$, a contradiction. With $\zeta=1$, triangular elimination in increasing frame order gives unitriangular action on the frame, including the last vector. This places $\gamma$ in $\mathcal B$ by mem_besselS_iff_frameImage. Therefore (2) applies with $H=D_1$, no links and $w=0$, giving

$$
 \sum_{s\in\Omega_i}\|A_{\mathcal B^c}(s)\|_{\rm HS}^2\le9 b^{-30}|B|C. \tag{3}
$$

## 3. Gram and discarded trace

Write $F_*=A_{\mathcal B^c}$. For any $x\in\mathbf C[G_i]$ whose left convolution has operator norm at most one, let $x*F_*(s)=\sum_t x(t)F_*(t^{-1}s)$ with the indicated single-factor embedding. The mask $1_{\Omega_{1-i}}$ commutes with this convolution. Moreover, for $u\in B$ the matrices $F_*(su)$ are obtained from $F_*(s)$ by a fixed unitary change on the array of entries, independent of $s$.

To check the latter assertion, lift $u^{-1}$ for each class $c'$ to a rational Bessel term over $(c',u^{-1},d)$ by F/NearTerms, exists_besselS_mem_termsOver. Two equal output classes force equal input classes by dividing the lifts and applying eq_and_mem_classUnip_of_besselS at the identity, so $c'\mapsto d$ is a permutation. F/AmplitudeSums, amplitudeSum_move, with identity left term and this right term reindexes the complement bijectively. Factor the right term as a unipotent times a middle isometry. The Bessel kernel changes on the second coordinate by the tensor of the local unitary middle actions, with a unipotent character of modulus one. Conjugation of a unitary matrix remains unitary. This proves the claimed change for the blocks, hence also for their linear combinations over $t$.

Consequently, by (3),

$$
 |B|\,\|(x*F_*)(1)\|_{\rm HS}^2
 \le\|1_{\Omega_{1-i}}(x*F_*)\|_2^2
 \le9b^{-30}|B|C.
$$

The delta at one and each $e_i$ qualify. By F/AmplitudeSums, amplitudeSum_besselS_one, $A_{\mathcal B}(1)=I$. Thus

$$
 \|I-L^*L\|_{\rm HS}\le3b^{-15}\sqrt C,\qquad
 \operatorname{tr}(I-L^*L)_+\le3b^{-15}C. \tag{4}
$$

The complement contribution to each projected trace has absolute value at most $3b^{-15}C$ by the same estimate, using the Hilbert–Schmidt pairing with $I$. Indeed $\operatorname{tr}(L^*U(e_i)L)=\sum_t e_i(t)\operatorname{tr}A(t^{-1})$ by adjunction.

For the subgroup contribution, take the semilocal set of all chosen places and their conjugates. Write $K$ for the integral group, $K_g$ for its principal congruence subgroup and $\mu$ for groupMeasure in F/TopFloor. The quotient is identified through reduction with $G$. On $G_i$ let $\phi(t)$ be the phase of a lift of the single-factor element $t$, zero unless the lift belongs to the unipotent times $K_g$. The right $K_g$ invariance makes it well-defined. Then

$$
 C^{-1}\operatorname{tr}A_{\mathcal B}(t^{-1})=\phi(t).
$$

For a unipotent lift this follows from amplitudeSum_besselU_mul on the right, the identity block and the matching of simple-root and global unipotent characters. Extend the lift by identity outside the semilocal set. Conversely a contributing diagonal rational term has middle component $\delta$ with its class conjugate integral and trivial in reduction at every chosen place above $q_{1-i}$. This follows by reading the middle component modulo the unipotent in termPosition. F/NearTerms, eq_one_of_reduceAt_eq_one, gives $\delta=1$. The inverse position is now a unipotent lift, as required.

Let $\phi^\natural$ be the average over conjugation by $G_i$. Integrating over the disjoint congruence cosets of these single-factor elements in the outer integral defining floorZeroForm gives

$$
 \mu(K_g)\mu(K)^2\sum_{t\in G_i}|\phi^\natural(t)|^2
 \le \operatorname{floorZeroForm}(K)
 \le \mu(K_g)\mu(K)\big(\mu(K)+2^{-n}\beta^2\big).
$$

For the second inequality use F/TopFloor, floorZeroForm_le_main_term, at $t_{\rm floor}=1$. Here $\beta$ is the volume of the nonunits, at most $b^{-9}$ by F/FixedLines, volume_nonunits_le, and $\mu(K)\ge2^{-n}$ by inv_two_pow_le_groupMeasure. The identity alone contributes one to the normalized sum. Removing it **before** Cauchy–Schwarz bounds the remaining sum of squares by $b^{-18}$. Centrality therefore gives

$$
 \left|\sum_t e_i(t)\phi(t)\right|
 =\left|\sum_t e_i(t)\phi^\natural(t)\right|
 \le p_i+\sqrt{p_i}\,b^{-9}.
$$

Since the two discarded projections commute, $I-R\le U(e_0)+U(e_1)$. Collecting both contributions gives

$$
 \operatorname{tr}((I-R)LL^*)\le( b^{-8}+\sqrt2 b^{-13}+6b^{-15})C
 \le1.001 b^{-8}C. \tag{5}
$$

## 4. The restricted orbital sum and all fixers

Order $W_0$ arbitrarily. For a prefix $A$ of length $a$ prescribe at each of its places a nonzero vector in the frame and a choice of primal or inverse-adjoint action. Let $H_A$ be their simultaneous stabilizer, with the prescriptions understood, and $y_a=b^{-6ka}$. Let $\Omega_A\subset H_A$ consist of those elements for which some place of $W_0$ has all leading minors of the frame Gram matrix nonzero. When $a=f$ use all of $H_A$.

### 4.1 Restricted sum

Apply (2) to all terms with $H=y_aD_0$, $X_0=q_0^a$. Then $H\ge\tau^{20}D_1$ since $y_a\ge\tau^{-24}$. Retain all links if $a<f$, and none otherwise. In the latter case $\tau^{12}/X_0^k\le b^{-7kf}\le y_f$. For either case the cut linkEnergy is at most $\nu^2 y_aD_0\,\mathcal K$ where

$$
 \mathcal K=(1+b^{-6})(1+b^{-9})
 \big((1+b^{-10})^f(1+b^{-6})+b^{-10}\big). \tag{6}
$$

Here is the detail for $a<f$. Use an arbitrary finite sum of nonzero link blocks, indexed by class pair, reduction and link, with the Bessel indices inside each block. The nonsingular reduction at the witnessing place implies every rational leading minor is nonzero by compatibility of frameProducts with reduction. By F/GlobalToLocal, exists_hasSum_cosetAmplitude, each cut block is a convergent sum over $\varrho$-tuples $p$ of limits of finite-place coset amplitudes. It has a last parameter $t\in E^\times$ with $|\Phi_v(t)|^2>N^2$ for every $v$, and a representative $\sigma$ fixing the hyperbolic pairs. Its link is determined by $\sigma$ through the indicated Weyl element. The tuples of class pair, reduction and $\sigma$ are therefore distinct.

Take a finite alphabet of elements of $E^\times$ containing every $t$ and truncate the $p$ sums to its Cartesian power. This truncation is cofinal because each finite set of tuples uses finitely many letters. Enlarge the star-stable set of finite places so that the alphabet consists of units off this set, $1/g$ is integral there and all the finitely many required term positions are integral there. At each such stage choose the intermediate group $Z$ of F/FiniteSystem, exists_finite_sieveSystem. This one group contains all lifts in question and its normalized kernels have bottom bound $(1+b^{-6})y_a$.

Group the blocks by $t$. Write $\lambda_{v,j}=S.\mathrm{frameScaleSq}(v,j)$, $h=|S.\mathrm{BesselCoord}|$, $o=\mathrm{openCellConst}$ and

$$
 R_*=\frac{\prod_v\left(\sqrt o\prod_{j=0}^{n-1}
 \lambda_{v,j}^{k-1+2(n-1-j)}\right)}{h},
 \qquad G_t=\left(\prod_v(|\Phi_v(t)|^2-N^2)\right)^{k-1}.
$$

In F/FiniteSystem, sum_blocks_le_topKernel, use the product of the infinite band kernels on the scaled tuples as the common Gram matrix. More precisely, the infinite factors are evaluated at $\lambda_{v,j}\Phi_v((p,t)_j)$ with the source unitOrOne convention. The product-vector correlations factor by Fubini, and the band_limits identity of F/BesselSystem removes the middle isometry for each factor. For the exact normalization let $d_j=k-1+2(\varrho-j)$. By normCorrelation the scalar multiplying the product correlation vector is

$$
 \rho_p=\frac{o^{f/2}}h
 \prod_v\left[
 \left(\frac{|\Phi_v(t)|^2-N^2}{N^2}\right)^{(k-1)/2}
 \prod_{j<\varrho}(\lambda_{v,j}|\Phi_v(p_j)|)^{d_j}\right].
$$

Indeed the final frame scale is $1/N$. The finite density at the padded tuple against one equals $\prod_{j<\varrho}(\prod_v|\Phi_v(p_j)|)^{-d_j}$ by N/RealPlace/LocalTheorem, headDensity, and F/GlobalToLocal, md_evalPlaces_rpow_half. Multiplying gives $\rho_p\,\mathrm{headDensity}=R_*\sqrt{G_t}$ as required.

The finite block theorem gives a factor $(1+b^{-6})S.\mathrm{packetConst}$ on the right and a factor $R_*^2$ multiplying the squared block norms on the left. One sufficiently small compact open additive subgroup works for all the finitely many $t$.

After summing in $t$, F/GlobalSieve, sieve, bounds the real kernel sum by

$$
 \frac{\operatorname{vol}(\widehat{\mathcal O})^n}
 {d_\infty\prod_{v,j}\lambda_{v,j}^2}
 \left[(1+b^{-10})^f(1+b^{-6})y_a+b^{-6kf-10}\right].
$$

Use packetConst_mul_mass_le from F/Setup and the exact identity

$$
 R_*^2=o^f(S.\mathrm{frameScaleProd}/h)^2
 \big/\prod_{v,j}\lambda_{v,j}^2 .
$$

This cancels the scale factors and leaves (6), since $b^{-6kf}\le y_a$. Both occurrences of $1+b^{-6}$ are needed. The bound is uniform in the finite-place stage, so first pass to the coset limits, then to the full tuple sums, and finally take the supremum over finite sets of squared block norms. There is no interchange of an infinite signed sum with the sieve.

Consequently

$$
 \sum_{s\in\Omega_A}E(s)\le y_aD_0(\sqrt{\mathcal K}+3b^{-15})^2. \tag{7}
$$

### 4.2 A maximum over prefixes

Take the maximum $Z_*$ of $\sum_{s\in H_A}E(s)/(y_aD_0)$ over the finitely many prefixes with all prescriptions. This includes the empty prefix. Choose a maximizing prefix and put $m_*=\sum_{s\in H_A}E(s)$. If $m_*=0$ or $a=f$, (7) suffices. Otherwise take just the next unused place $w$, let $q=q_0$ and write $g_s=s_{0,w}$. Each additional primal or dual vector stabilizer has mass at most $b^{-6k}m_*$, by maximality.

On the permutation space of $\mathbf F_q^r$, let $\pi(s)\delta_x=\delta_{g_s x}$. The operator $T=\sum_{s\in H_A} E(s)\pi(s)$ is positive. Indeed it equals

$$
 \frac1{|H_A|}\left(\sum_{a\in H_A}V_a\otimes\pi(a)\right)^*
 \left(\sum_{a\in H_A}V_a\otimes\pi(a)\right)
$$

where each $V_a$ in this display acts as a vector from $\mathbf C$ to the Hilbert–Schmidt space. Let $F_l$ be the first $l$ frame columns, $J_w$ the reduced symmetric split Gram matrix and $Y_l=J_wF_l$. For $v,u\ne0$ in $\mathbf F_q^l$, the diagonal entries of $T$ at $\delta_{F_lv}$ and at the normalized Fourier vector $q^{-r/2}\psi((Y_lu)^t x)$ are respectively the masses fixing $F_lv$ under $g_s$ and $Y_lu$ under $g_s^{-t}$. The latter is exactly the inverse-adjoint prescription for $F_lu$. Both entries are at most $b^{-6k}m_*$. Cauchy–Schwarz for $T$ gives

$$
 \left|\sum_{s\in H_A} E(s)\psi(u^tY_l^tg_s F_l v)\right|
 \le q^{r/2}b^{-6k}m_*.
$$

Count nonzero kernel vectors of $Y_l^tg_s F_l$ by summing in $v\ne0$ and averaging over all $u$. The zero character contributes at most $m_*$. A singular matrix contributes at least $q-1$ nonzero kernel vectors. The singular mass for this minor is therefore at most

$$
 \frac{1+(q^l-1)q^{r/2}b^{-6k}}{q-1}\,m_*.
$$

Here $1\le l\le n$, $11(l+r/2)\le5.5k+22n\le5.511k$. The union over all minors costs at most $2b^{-9}m_*$, since $q\ge b^{10}$ and $n\le b/1000$. Failing the restricted test forces failure at this particular place. Hence $Z_*\le(\sqrt{\mathcal K}+3b^{-15})^2/(1-2b^{-9})$. Any prescribed subset can be made a prefix. Taking the empty one gives

$$
 M\|\bar V\|_{\rm HS}^2\le
 \frac{(\sqrt{\mathcal K}+3b^{-15})^2}{1-2b^{-9}}C^2
 \le (1+2.000001 b^{-6}) C^2. \tag{8}
$$

For the scalar inequality use $(1+b^{-10})^f\le \exp(b^{-9})\le1+2b^{-9}$ and $\sqrt{\mathcal K}\le2$ in the cross term. With $z=b^{-1}$ and $K'=(1+z^6)(1+z^9)((1+2z^9)(1+z^6)+z^{10})$, the excess over one divided by $z^6$ is bounded by

$$
 \frac{K'-1+2z^9+12z^{15}+9z^{30}}{z^6(1-2z^9)} .
$$

After cancellation this is increasing on $0<z\le.001$ and is less than $2.000001$ at the upper endpoint.

## 5. Spectral coverage in the Petersson space

Set $\eta=3b^{-15}+1.002b^{-8}$. Clip the eigenvalues of $B_sB_s^*$ above one to one, obtaining $0\le C_s\le P_s$ with $C_s\le RV_sR$. Counting zeros on the source side gives $\operatorname{tr}C_s=C-\operatorname{tr}(I-B_s^*B_s)_+$. Expand

$$
 I-B_s^*B_s=I-J+J(I-L^*L)J+JL^*U_s^*(I-R)U_sLJ .
$$

The trace of the positive part is the maximum of the trace pairing with positive contractions. Equations (4), (5), the ramifier estimate and commutation now give $\operatorname{tr}C_s\ge(1-\eta)C$. Every range has at least that rank and $D>0$. In fact the dimension comparison is now two-sided. By trace Cauchy–Schwarz and (8),

$$
 (1-\eta)^2 C^2\le(\operatorname{tr}\bar C)^2\le
 D\|\bar C\|_{\rm HS}^2\le
 (D/M)(1+2.000001b^{-6})C^2 ,
$$

so $(1-2.00001b^{-6})M\le D\le M$.

Since positive order increases the squared Hilbert–Schmidt norm and orthogonal compression contracts it, (8) gives

$$
 \|\bar C-(C/D)I_{\rm rows}\|_{\rm HS}^2
 \le (2.000001 b^{-6}+2\eta)C^2/D
 \le 2.00001 b^{-6} C^2/D.
$$

On an orthonormal eigenbasis of $\bar P$, each low eigenvector contributes at least $(1-\alpha)^2 C^2/D^2$ to the sum of squared diagonal discrepancies. This proves (1). For SourceSpectralCoverage use Petersson orthonormal coordinates on the rows, take the matrix of $\mathrm{projectedPoincare}(s)\circ(\mathrm{ramifyingOp}(\mathrm{univ})).\mathrm{rangeRestrict}$ from all columns to the rows in any column basis, and project onto the high eigenspace at $C/(4D)$. This gives the required $D$ by $C$ matrices and the positive semidefinite inequality. The choice of an orthonormal basis here imposes no isometry on the coefficient arrays with their sup norm.

### 5.1 Direct selection with the rounding cost absorbed

For the common family in Join one can avoid a fixed spectral threshold. Let $v=2.00001b^{-6}$ and $\xi=C/D\le(1-\eta)^{-1}<2$. If the current span has uncovered fraction $u$ and $Z$ is the orthogonal projection onto its complement, then

$$
 \operatorname{tr}(Z\bar P)\ge\operatorname{tr}(Z\bar C)
 \ge C(u-\sqrt{vu})
$$

by the Hilbert–Schmidt estimate and $\|Z\|_{\rm HS}=\sqrt{uD}$. Whenever $u>v$, some new translate gains at least this rank since $\operatorname{tr}(ZP_s)$ is the sum of squared singular values of $Z$ on its range, each at most one. For the new fraction $u'$ the tangent line to the square root gives

$$
 \sqrt{u'}-\sqrt v\le(1-\xi/2)(\sqrt u-\sqrt v).
$$

Thus for $v<\epsilon<1$ and $A=(1-\sqrt v)/(\sqrt\epsilon-\sqrt v)$ one needs at most $\lceil\log A/(-\log(1-\xi/2))\rceil$ translates. Stop early if $u\le\epsilon$. When $\log A\ge2$ the count $T$ satisfies

$$
 T\xi\le 2(1-\xi/4)\log A+\xi\le2\log A,
$$

using $-\log(1-z)\ge z/(1-z/2)$ from convexity of $1/(1-z)$. At $\epsilon=2/b^2$, $\sqrt v\le1.5b^{-3}$, so $e^2<A\le b/1.414$. Consequently

$$
 TC\le(2\log b-.69)D,\qquad
 D-\dim\sum_{s\ \mathrm{selected}}\operatorname{im}B_s\le2D/b^2 .
$$

Indeed $2\log(1.414)>.69$ already from the first two positive terms of the series for $4\operatorname{arctanh}(.414/2.414)$. This is a choice of one list before the short spanning columns are selected. It gives the same rank for the actual maps and does not alter any local charge per selected translate.

## 6. A direct estimate for the physical theta metric

We give a second argument to establish the physical variant. Near-isometry is needed because an arbitrary invertible map can distort a family of projections.

### 6.1 Two independent counts of lattice chains

At the first arrows of the triangle with Boolean parameter false, at twist one, the ranks are $r,6r$ by card_gridIndex. The data inequalities give $r\ge10000$, $1\le m\le r$, $[E:\mathbf Q]=2f\le r^3$. For the degree bound use N/Data/Magnitudes, the instance for $r$ and hasLogBound_f. They give $\log r\ge5\log X$ and $\log f\le11\log X+\log(\log b)/5+P.c$. The admissible scale absorbs the last terms and $\log 2$ in $4\log X$. For any set of places $A$ in localLevel and any character $\chi$ as in L/SiegelWeil/RallisInner/SharpData, we claim

$$
 \sum_{\gamma\ne 1}
 |\mathrm{vacuumCoeff}(6r,\chi,\mathrm{cosetRep}(\gamma))|
 \le 64 r^6 2^{-r}\le 1/(200m). \tag{9}
$$

The sum is over the actual quotient of the finite adelic unitary group by localLevel. For $g=\mathrm{cosetRep}(\gamma)$, record the lattices $L'_w=g_w L_w$ for $L_w=\mathcal O_w^r$. This tuple determines the coset. Indeed equality implies $g_w^{-1}g'_w$ is integral invertible for every $w\in A$. Only finitely many entries differ from the standard lattice. Let $I_w=L_w\cap L'_w$ and put

$$
 [L_w:I_w]=q_w^{a_w},\qquad [L'_w:I_w]=q_w^{b_w}.
$$

By norm_finMultiplier_sq and finMultiplier_inv in L/Weil/Construction/FiniteMultiplier applied to $g$ and $g^{-1}$,

$$
 \prod_w q_w^{a_w}=\prod_w q_w^{b_w}
 =\|\mathrm{finMultiplier}(g)\|^2=:N_*.
$$

The formula at $g$ gives the second index, since $g^{-1}$ maps $L'_w/I_w$ to $L_w/(L_w\cap g_w^{-1}L_w)$. The formula at $g^{-1}$ gives the first index. The global lattice quotient factors because all but finitely many local quotients are zero. The character is unitary, so the summand is exactly $N_*^{-3r}=\prod_w q_w^{-3r(a_w+b_w)/2}$. If $\gamma\ne1$, **both** exponent families are nonempty. This saves an entire tail factor.

For fixed lengths $a,b$ at $w$, there are at most $q_w^{r(a+b)}$ possibilities for $L'_w$. Choose a composition series down to $I_w$ inside $L_w$ and then up to $L'_w$ from $I_w$. At each downward step choose a residue hyperplane and at each upward step a residue line in the quotient of the inverse-uniformizer lattice by the current one. Each has $(q_w^r-1)/(q_w-1)\le q_w^r$ choices. Every lattice occurs since finite-length modules over a DVR have such series. Overcounting chains and dropping all compatibility conditions except the two nonemptiness conditions yield

$$
 \sum_{\gamma\ne1}|\mathrm{vacuumCoeff}|
 \le\left(\prod_w(1-q_w^{-r/2})^{-1}-1\right)^2 .
$$

This is first an inequality for each finite subset of cosets, taking the finite union of its supports. For the product estimate, $\sum_w q_w^{-2}\le [E:\mathbf Q]\sum_{j\ge2}j^{-2}\le r^3$, since at most $[E:\mathbf Q]$ places lie over each rational prime. Thus $s=\sum_w q_w^{-r/2}\le4r^3 2^{-r/2}\le1/2$. Every finite product of the factors $1-q_w^{-r/2}$ is at least $1-s$. Consequently the right side is at most $(2s)^2$, proving (9). The final scalar inequalities hold at $10000$ and improve thereafter by comparing consecutive terms. This count uses the actual left cosets $g\cdot\mathrm{localLevel}$ even at nonsplit places and does not require independent realization of local tuples.

### 6.2 From first arrows to the ordered chain

In N/Exchange/TriangleArrows, hasSum_inner_triLift, specialize to that triangle and twist one. Use the notation $j_i$ for the isometric identifications of its base, $a_{i,h}$ for the upward arrows, $d_{i,h}$ for the descending arrows and $w_h$ for the positive order weights. Let $S_i$ be the base operator with pairing

$$
 \langle x,S_i y\rangle
 =w_0\langle a_{i,0}j_i x,a_{i,0}j_i y\rangle .
$$

The right side is the given Rallis sum with one scalar $C_i$ divided by the residue-matrix count. The set $A$ above is the complement of the conjugate closure of the triangle modulus places. The identity coset representative is integral at $A$ and supported on $A\cup\bar A=A$, hence belongs to the chosen level since all the chosen places lie in the modulus. Its vacuum coefficient has norm one and its action fixes the base. Write $c_i$ for the scalar including the residue divisor and this coefficient. Every other translate is unitary for the Petersson pairing. Equation (9), Cauchy–Schwarz and duality give

$$
 \|S_i-c_i I\|\le |c_i|\delta,\qquad
 \delta=64r^6 2^{-r}.
$$

For clarity, the following ordered product follows directly from IsTriangle.length_one and weightedChain_descent of N/Exchange/TriangleNorms, applied to the triangle of exists_isTriangle false. The extra adjoint hypothesis in the latter source is the equality of the Boolean parameter to false, which holds here. Write $W_{i,h}$ for the length-$h$ weighted chain and suppress the base inclusion in its argument. Then

$$
 \langle W_{i,h}x,W_{i,h}y\rangle
 =K_{i,h}\langle x,S_i\cdots S_{i+h-1}y\rangle . \tag{10}
$$

At $h=0$ this is isometry. For the step from $h$ to $h+1$ put $A_x=W_{i,h+1}x$ and $B_y=W_{i+1,h}y$. The length-one adjoint relation gives $d_{i,0}a_{i,0}j_i x=j_{i+1}z_x$ with $w_0\langle z_x,v\rangle=\langle x,S_i v\rangle$. The two descent relations for scalars $\beta,\kappa$ read

$$
 W_{i+1,h}z_x=
 \frac{w_{h+1}}{w_1w_0\overline\beta}\,d_{i,h}A_x,
 \quad
 \langle A_x,A_y\rangle=w_h\kappa\langle d_{i,h}A_x,B_y\rangle .
$$

Here $\beta$ cannot vanish. In the source division convention that would give zero on the right of the first formula for every $x$, contradicting injectivity of the shorter weighted chain and of $x\mapsto z_x$ on a nonzero base. Equivalently, writing the relation as the existence of a scalar multiplying $d_{i,h}A_x$, that scalar must be nonzero by the same reasoning. These injections are eq_zero_of_weightedChain and length_one. Substitution and linearity in the second variable give (10) with $K_{i,h+1}=w_h\kappa w_1\beta K_{i+1,h}/w_{h+1}$. No commutation of factors is required.

In N/Exchange/ChainNorms, inner_iotaAtLevel identifies the $\Theta_1$ pairing on rows with (10) at $(0,m)$ multiplied by the final level index and Weyl dimension. The rows embed isometrically in the triangle base by keeping the same underlying form. The principal-level lift is injective by iotaAtLevel_injective. Expand the ordered product around $\prod_i c_i$. The operator error is bounded by $|\prod_i c_i|((1+\delta)^m-1)$. Since $m\delta\le1/200$, this relative error is at most $1/199$. With $t$ the absolute value of the total scalar, including $K_{0,m}$, the index and dimension, the reverse triangle inequality gives

$$
 (198/199)t\|x\|^2\le\|\Theta_1 x\|^2\le(200/199)t\|x\|^2 .
$$

Injectivity and $D>0$ give $t>0$. No assumption about the phase of a product of complex scalars is needed.

## 7. Physical projections and multiplicities

Regard $T=\Theta_1$ as an isomorphism onto its Hilbert image. For each Petersson range $F_s$, projection onto $TF_s$ satisfies

$$
 \widehat P_s\ \ge\ ((200/199)t)^{-1}T P_s T^*,
$$

because the operator on the right is a positive contraction supported there. If $\bar P\ge(\alpha C/D)P_H$, then $TP_HT^*$ has rank $\dim H$ with every nonzero eigenvalue at least $(198/199)t$ by restricting $T^*T$ to $H$. This proves the claimed physical threshold through the min-max principle. Taking $\alpha=1/2$ gives fewer than $9D/b^6$ low dimensions even at $.495C/D$.

N/Seesaw/GradingsOfY, iota_principalRep, intertwines the principal action with the group lift at the last level. Under the algebraic form identification this is ordinary right translation, by toAlgForm_formRep. LevelForm.inner_eq_petersson identifies its pairing with the invariant Petersson pairing times the fixed level index and weight dimension. Hence $TU_sT^{-1}$ is unitary on the image. Since $F_s=U_sF_1$, it conjugates $\widehat P_1$ to $\widehat P_s$.

Decompose this finite unitary representation orthogonally as $\bigoplus_\pi V_\pi\otimes\mathbf C^{m_\pi}$ with inequivalent irreducibles of dimensions $d_\pi$. Schur's lemma kills the off-type blocks of the average and gives, on each type,

$$
 I_{d_\pi}\otimes
 \frac{\operatorname{Tr}_{V_\pi}((\widehat P_1)_{\pi\pi})}{d_\pi}.
$$

Indeed each copy-to-copy slice averages to an intertwiner with unchanged trace on equal types. Diagonalize the unnormalized partial trace in the multiplicity factor, writing its eigenvalues as $\lambda_{\pi,j}$. In the resulting basis they are the sums of the corresponding $d_\pi$ diagonal entries of $\widehat P_1$. Pull these coordinates back by $T$, so their Euclidean pairing is literally $\langle\Theta_1x,\Theta_1y\rangle$. In these coordinates the group matrices and range projections satisfy all covariance identities, and

$$
 \sum_\pi d_\pi\#\{j:\lambda_{\pi,j}<d_\pi C/(4D)\}
 <9D/b^6\le2D/b^2.
$$

This realizes SourceIsotypicCertificate with the multiplicities intact. It gives the S3 geometric step on the specified arithmetic dependencies. The marked integral clearing, fitted twist and period estimates and the independent analytic branches require separate arguments.

## Checks and boundaries

Orbital_checks.py verifies the scalar bounds with exact rationals and tests the Fourier inequality on the binary general linear groups in dimensions two and three, including restrictions to a stabilizer. The 580 pair checks and 50 singular-mass checks use synthetic positive-type weights. They supply no evidence about the analytic estimates on a particular automorphic space.

The estimates above cover both the integer and compact selections whenever the selected datum is of the stated Data type. For example, after the update of logX₁ in N/ArithmeticOnly one first checks the replacement scale proof, then invokes F/FillingData, F/FillingAdmissible and filling_fits on the updated datum. No claim concerns a modification outside that class. Auxiliary spanning and clearing in N/Exchange/CrudeRows are separate from this orbital argument.
