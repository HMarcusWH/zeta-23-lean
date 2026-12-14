# S3 direct coverage by finite Jordan sums and sampling without replacement

**Paper result for PR 333 at [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101).** The following proof uses the stated lower arithmetic results from the attributed Alpöge / Claude / Anthropic source, upstream 72fead102f663d5c7a407964a13dc0cf9d977207. It derives the literal Petersson coverage and enough-forms statements for every admissible datum. It also gives a quantitative frequency of successful lists. Two features are an elementary replacement of the finite central trace step by weighted Jordan-class counts and a trace bound for random lists that works without simultaneous diagonalization.

This is a proof relative to retained lemmas. Its independent parts are the indicated replacements. It does not reconstruct the complete lower source or give a compiler or dependency receipt. In particular the restricted second-moment input still uses a nonintegral orbital estimate. The finite calculation below does not remove that use.

## 1. Statement

Use [S3/Targets](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S3/Targets.lean), [S34/JointDefinitions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S34/JointDefinitions.lean) and [Common/EndgameDefinitions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Common/EndgameDefinitions.lean). Fix arbitrary admissible data $\mathcal D$. Put $C=\dim_\mathbf C\mathcal D.\mathrm{Column}$, $D=\mathcal D.\mathrm{rowDim}$, $b=\mathcal D.b$, $e=b^{-4}$. Let $P_s$ be the Petersson orthogonal projection onto the **literal** range of $\mathcal D.\mathrm{projectedPoincare}(s)$. An overbar on a family denotes uniform average over the full principal level group $G$.

I obtain $C,D>0$ and, counting multiplicities,

$$
 \#\{\lambda(\bar P)<\alpha C/D\}
 \le \frac{18 eD}{(1-\alpha)^2}\qquad(0<\alpha<1). \tag{1}
$$

For a uniform subset $t$ of size $T\le|G|$, set $n(t)=\dim\sum_{s\in t}\operatorname{ran}P_s$ and $\mu=(1-4e)C/D$. Then $0<\mu\le1$ and

$$
 \mathbb E\frac{D-n(t)}{D}
 \le D^{-1}\operatorname{tr}(I-\bar P)^T
 \le (1-\mu)^T+18e. \tag{2}
$$

Thus with $TC\le (2\log b-.69)D$ there is a set giving $D-n(t)\le 2D/b^2$. The same size budget also gives a **positive fraction** of the lists with $D-n(t)\le4D/b^2$. An explicit form for arbitrary failure tolerance is given in §7. Taking $\alpha=1/4$ gives the required high spectral subspace. These prove the direct branch of S3.10 and S3.11 on the stated lower inputs. Section 8 distinguishes how S3.12 can use a retained or independently supplied local estimate.

## 2. Finite local lemma

Let $q\ge3$ be a prime power, $m\ge1$, $\rho\ge0$, $r=m+2\rho\le q$. In $\mathrm{GL}_r(\mathbf F_q)$ use block order

$$
 1,\ldots,1,\ m,\ 1,\ldots,1
$$

with $\rho$ singleton blocks on each side. Let $U$ be the block upper unipotent radical. Let $\phi$ equal a character on $U$ and vanish elsewhere. The character is a nontrivial additive character of a linear combination of the entries between consecutive singleton blocks on the same side, the last left row on a fixed nonzero middle vector $z$, and the first right column against a fixed nonzero middle covector $\ell$. All coefficients on these simple entries are nonzero. The pairing $\ell z$ may even vanish. For $\rho=0$ put $\phi=1_{\{1\}}$. Let $\phi^\natural$ be its conjugation average. Then

$$
 \sum_{x\ne1}|\phi^\natural(x)|^2 \le 32 q^{-2m+6\rho}. \tag{3}
$$

Here is a proof with constants. Write $u=1+N$. For a nilpotent matrix $M$ of size $n$ and Jordan type $\lambda$ put

$$
 K_a=\ker M\cap\operatorname{im} M^{a-1},\qquad
 c_a=\dim K_a=\#\{i:\lambda_i\ge a\},\qquad
 d_\lambda=\tfrac12(n^2-\sum_a c_a^2).
$$

For $v\ne0$ in $\ker M$ call $\max\{a:v\in K_a\}$ its height. An extension by the row $x$ has matrix
$$
 M_x=\begin{pmatrix}0&x\\0&M\end{pmatrix}.
$$
Writing $v_0$ for the new first coordinate vector, $v_0\in\operatorname{im} M_x^a$ for $a\ge1$ exactly when $x$ is nonzero on $K_a$. Indeed the first component of $M_x^a(0,y)$ is $xM^{a-1}y$ and $M^{a-1}\ker M^a=K_a$. Consequently if $x$ vanishes on $K_1$, its extension adds a length-one block. Otherwise let $a$ be the largest integer with $x|_{K_a}\ne0$. Then a block of length $a$ grows to $a+1$. This follows also from the ranks of the powers, which increase by one exactly through power $a$, including the zeroth power. In the first case set $a=0$. In both cases the new height of $v_0$ is $a+1$, $c_{a+1}$ alone increases, and
$$
 d_{\lambda'}-d_\lambda=n-c_{a+1}.
$$

For any given nonzero $v\in\ker M$, use weight $\psi(xv)$ with $\psi$ nontrivial. Annihilator orthogonality gives total weight of the $a=0$ extensions $q^{n-c_1}$, and for $a\ge1$ the weight is
$$
 q^{n-c_{a+1}}1_{v\in K_{a+1}}-
 q^{n-c_a}1_{v\in K_a}. \tag{4}
$$
It depends only on the current type and height. Both its absolute value and the unweighted count are at most $q^{d_{\lambda'}-d_\lambda}$. When $M=0$ the only nonzero extension type has total weight $-1$ and $d_{\lambda'}-d_\lambda=n$. This first nontrivial step gains a factor $q^{-n}$.

Begin with the zero middle matrix, adjoin the left rows from inside out and then the right columns from inside out. At each left step the character is exactly (4), first with $v=z$, then with $v$ the previously adjoined coordinate vector, up to nonzero scaling. At each right step apply (4) to the transpose. Its first distinguished vector is the transpose of $\ell$ extended by zeros on the left coordinates, in the transposed kernel since all middle output rows are zero after the left stage. Subsequent distinguished vectors are the newly adjoined coordinate vectors. All left-to-right entries are included as free variables in the right extensions.

For each type weight totals by $q^{-d_\lambda}$ when taking absolute sums. At most $r$ choices of $a$ are possible at any step. The total normalized unweighted count after the left stage is at most $r^\rho$. The normalized sum of absolute **weighted** totals for nonzero left types is at most $r^\rho q^{-m}$ by the first nonzero transition. This last assertion groups by successive types and the current distinguished height, which is determined after each step by the transition. It does not take absolute values before the row sum in (4).

The change of direction needs care. For a fixed left matrix $M$, let $h$ be the initial right height. If $h>1$, the extended covector $\ell$ belongs to the row space of $M$. Its projection to the middle coordinates then lies in a subspace of dimension at most $\rho$. Conditional on a left Jordan type and the dimension of this projected space, the **unweighted** subspace is uniform by the action of $\mathrm{GL}_m$ changing middle coordinates. Thus the exceptional fraction is at most $(q^{\min(\rho,m)}-1)/(q^m-1)\le q^{\rho-m}$. No invariance of the character is used here.

For fixed left type, first replace every initial right height by one in the transition sums. This is a formal substitution in (4), summing only over possible types. No vector of height one needs to exist in that type. The right sums, normalized by the increments of $d$, have absolute total at most $r^\rho$. For nonzero left types the resulting normalized final mass is at most $r^{2\rho}q^{-m}$. For the zero left matrix and nonzero final type the first nonzero right step gives at most $r^\rho q^{-m}$. Restoring the true heights on the exceptional left matrices costs at most $2 r^{2\rho}q^{\rho-m}$ by the unweighted bound. Therefore
$$
 \sum_{\lambda\ne(1^r)}
 q^{-d_\lambda}\left|\sum_{1+N\in U,\ N\text{ of type }\lambda}\phi(1+N)\right|
 \le4r^{2\rho}q^{\rho-m}.
$$
The commutant of type $\lambda$ has vector-space dimension $\sum_{i,j}\min(\lambda_i,\lambda_j)=\sum_a c_a^2$ by mapping generators of cyclic Jordan blocks. The invertible centralizer is a subset. Since $|\mathrm{GL}_r|\ge q^{r^2}(1-\sum_{j\ge1} q^{-j})\ge q^{r^2}/2$, the conjugacy class has size at least $q^{2 d_\lambda}/2$. On that class the conjugation average equals the class sum divided by class size. Squaring the last absolute-sum bound and multiplying by two proves (3). All other conjugacy classes contribute zero.

## 3. Identifying the actual phase and replacing the F2 main term

Write F for [New/Filling](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling). Use $\rho=\mathcal D.\varrho$, $n=\rho+1$, $m=|\kappa|+1=k+1$, $r=k+2n-1$, $f$ chosen places at either level prime. This local $m$ differs from the number of arrows. The size assumptions in F/Setup and F/FillingAdmissible give $b\ge1000$, $2000 n\le k\le f\le b/1000$, $b^{10}\le q_i\le b^{11}$, and $N-1\ge b^9$. Thus (3) applies. Put $G_i=\prod_{w\mid q_i,\ w\ {\mathrm{chosen}}}\mathrm{GL}_r(\mathbf F_{q_i})$ and $G=G_0\times G_1$ by the source reindexing.

Write $A_T(s)$ for the full Bessel-coordinate amplitude matrix of the term set $T$ divided by $\nu=\mathrm{unipCovolume}$, and $\mathcal B$ for the rational Bessel subgroup. For $s\in G_i$ inserted into the full group with the other factor equal to one, we have
$$
 \operatorname{tr} A_{\mathcal B}(s^{-1})=C\,\phi_i(s), \tag{5}
$$
where $\phi_i$ is the product over the $f$ chosen places of functions as in (3).

To verify this identity, reduce in the lattice basis of F/EichlerFlag. On the split pair $(w,\bar w)$, the two reductions are $a$ and $J^{-1}a^{-t}J$ by F/LevelBridge, `intGL_map_reduceAboveG`, with $J$ the symmetric split Gram matrix. In order $e_1,\ldots,e_\rho$, middle, $e_\rho^*,\ldots,e_1^*$, integral unipotents reduce onto the full $U$. In fact lift the first matrix freely in the block radical, and take its inverse adjoint at the conjugate place. Both remain integral block unipotent since $J$ exchanges the outer flags and is unimodular in the middle. Use identity at all other places. The simple entries on the first flag and its terminal entry into $z$ supply the left characters. In the inverse adjoint, inversion negates the first off-diagonal blocks. Transposition and $J$ swap the two outer flags, giving the right simple entries up to sign and the first right column paired with the middle row $z^tJ_{\mathrm{mid}}$ up to sign. This covector is nonzero by unimodularity. The two additive characters really are nontrivial on each factor. By F/LevelBridge, `forall_selfDualChar_mul_eq_one_iff` and `inv_gIdele_smul_mem_iff`, the annihilator of the integral pairing scaled by $g^{-1}$ is precisely the congruence ideal. A trivial factor would include a nonzero residue supported there in that annihilator.

For a unipotent lift, F/AmplitudeSums, `amplitudeSum_besselU_mul` and `amplitudeSum_besselS_one`, give (5) using the right lift and identity on the left. Conversely a diagonal-class rational Bessel term has middle component $\delta$ in the rational standard unitary group of rank $k$. In its diagonal term position the finite middle is the conjugate of $\delta$ by the class representative. Integrality of this middle and identity reduction above $q_{1-i}$ follow by reading the middle block modulo the unipotent, as in F/LatticeChart, `reduction_inclHFin_eq_one_iff`. Equivalently use the Bessel factorization, `mem_unitaryLevel_of_besselU_mul` and `besselH_apply_eq_or` at the integral and congruence levels. F/NearTerms, `eq_one_of_reduceAt_eq_one`, gives $\delta=1$. The inverse position is now an integral unipotent lift of $s$. This proves vanishing outside the indicated radical.

Let $E_i$ be the central bad-type idempotent at $G_i$, with $p_i=E_i(1)\le b^{-8}/2$ by the separate good-label count. It is self-adjoint and $\sum_t|E_i(t)|^2=p_i$. By (3) and independence of the finite factors,
$$
 \sum_{t\ne1} |\phi_i^\natural(t)|^2
 \le (1+32 q_i^{-2m+6\rho})^f-1 \le b^{-30}.
$$
For the last inequality $2m-6\rho\ge4$, $q_i\ge b^{10}$, $f\le b/1000$ and $(1+u)^f-1\le 2fu$ for $0\le fu\le1$. Centrality allows averaging by conjugation first. Cauchy–Schwarz away from the identity gives
$$
 \left|C^{-1}\sum_{s\in G_i} E_i(s)\operatorname{tr} A_{\mathcal B}(s^{-1})-p_i\right|
 \le b^{-15}\sqrt{p_i}. \tag{6}
$$
This uses no estimate for a nonintegral phase. It replaces the use of `re_trace_besselS_le` in the finite main term.

## 4. Lower arithmetic inputs and actual normalized maps

The next steps retain the original arithmetic estimates in F/Moments **below** its filling theorem. To make the dependency boundary unambiguous the two substantial analytic inequalities used here are the following.

* F1. For the complement of the Bessel subgroup, a central idempotent $x$ on a single level factor, and $s$ inserted as in (5), the sum of Euclidean row norms of $\sum_s x(s) A_{\mathcal B^c}(s^{-1})$ is at most $eC$. This is `Filling.sum_norm_amplitudeSum_le`. It includes $x=1$ in the group algebra.
* Restricted F3. Set $M=|G|\cdot\mathrm{besselDegree}\cdot\operatorname{mass}(E,r)$ and $D_0=|G|C^2/M$. Prescribe at each place of a subset $A$ above $q_0$ a nonzero vector of the frame span fixed by the primal or inverse-adjoint action. Write $H_A$ for the subgroup satisfying them all. Write $\Omega_A$ for those $s$ in $H_A$ at which every leading frame minor is nonzero at some common chosen place above $q_0$, dropping this minor condition when $|A|=f$. For $Y(s)=\|A_{\mathrm{all}}(s)\|_{\mathrm{HS}}^2$, the retained inequality `Filling.energy_fixingSet_le` reads
$$
 \sum_{s\in\Omega_A}Y(s)\le (1-e)(1+9e)D_0 b^{-6k|A|}. \tag{7}
$$
This uses the original global and local analytic inputs, including the nonintegral estimate for fixed lines. The substitutions (3) and (6) concern a different calculation.

Use the Euclidean class-by-Bessel coordinate space $X$, of dimension $C>0$ by the class of one and nonempty Bessel indices. Let $U_s$ denote the unitary principal representation and $L$ the coordinate Poincaré map divided by $\sqrt{\operatorname{vol}(K(g))\nu}$. By `Filling.Fits.petersson_poincare` in the source convention linear in the second argument,
$$
 A_{\mathrm{all}}(s)_{ab}=\langle U_sLe_b,Le_a\rangle .
$$
Thus the amplitude is the entrywise conjugate of $L^*U_sL$. Write $R=U((1-E_0)(1-E_1))$. By expanding the product of the two tuple sums this is the central orthogonal projector onto the actual rows. We retain $D\le M$ from F/RowDimension. All these assertions use the same datum $\mathcal D$.

For a matrix $Z$, let $\|Z\|_1$ denote the trace norm, bounded by the sum of its Euclidean row norms by expansion into rank-one rows. Taking $x=1$ in F1 gives $\|I-L^*L\|_1\le eC$. Also $\operatorname{tr}(L^*U(E_i)L)=\sum_s E_i(s)\operatorname{tr} A_{\mathrm{all}}(s^{-1})$ by adjunction. Therefore (6), F1 and commutation of the two bad projections give
$$
 \operatorname{tr}\big((I-R)LL^*\big)
 \le (2e+b^{-8}+\sqrt 2\,b^{-19}) C . \tag{8}
$$

Let $J$ be the orthogonal projection in $X$ onto the image under `Data.columnCoords` of the ramified columns. The zero-subspace instance of `Data.ramifyingOp_finrank_comap_and_short` gives $\operatorname{codim} JX\le f C/(N-1)\le .001 b^{-8} C$. Indeed the ramified columns are the range of the ramifying operator on all columns. From `Data.poincare`, `Data.scaledInclusion`, `Data.goodProjTranslate` and `Data.projectedPoincare` the range in the question is exactly that of
$$
 B_s=R U_s L J .
$$
Only a coordinate isomorphism and nonzero factors from normalization, the seesaw unit and $|G|$ have been discarded. No isometry of column coordinates is asserted. In particular these ranges really are translates because $R$ commutes with $U_s$.

## 5. From a restricted estimate to the mean

For completeness the maximum argument here is the one from the prior Orbital §4.2, now applied directly at the retained constant (7). It avoids the unrestricted positive-type lemma as an input. Set $V_s=U_s LL^*U_s^*$. Then $\langle V_a,V_b\rangle_{\mathrm{HS}}=Y(a^{-1}b)$ by cyclicity. Choose a subset $A$ and prescriptions maximizing $b^{6k|A|}\sum_{s\in H_A} Y(s)$, and put $m_*=\sum_{s\in H_A}Y(s)$. If $m_*=0$ or $A$ is full, (7) suffices. Otherwise fix any unused place $w$ over $q=q_0$. Every additional primal or dual vector stabilizer has mass at most $b^{-6k}m_*$, by maximality.

Write $g_s=s_{0,w}$ in the reduction coordinates and let $\pi(s)\delta_x=\delta_{g_s x}$ be the permutation representation on the residue vector space. Then $T=\sum_{s\in H_A}Y(s)\pi(s)$ is positive semidefinite because it is $|H_A|^{-1}Z^*Z$ with $Z h=\sum_{a\in H_A} V_a\otimes\pi(a)h$. For $1\le l\le n$ let $F_l$ list the first $l$ frame columns. For nonzero $v,u\in\mathbf F_q^l$, test $T$ on $\delta_{F_lv}$ and the normalized character $q^{-r/2}\psi((JF_lu)^t x)$ where here $J$ denotes the reduced split Gram matrix only. The Fourier diagonal is the mass fixing $JF_lu$ by $g_s^{-t}$, hence the stated inverse-adjoint condition. Cauchy–Schwarz bounds the sum of $Y(s)\psi(u^t F_l^t J g_s F_l v)$ by $q^{r/2}b^{-6k}m_*$ in modulus. Character orthogonality in $u$ counts the nonzero kernel vectors of the minor. The zero character gives at most $m_*$ after summing and normalizing, and every singular minor has at least $q-1$ nonzero kernel vectors. Its mass is at most
$$
 \frac{1+(q^l-1)q^{r/2} b^{-6k}}{q-1}m_* .
$$
Since $11(l+r/2)\le5.5k+22n\le5.511 k$, the union over $l$ costs at most $2b^{-9}m_*$. Outside this union every leading minor at $w$ is good. Hence $(1-2b^{-9})m_*$ is at most the right side of (7). Since $2 b^{-9}\le e$, comparing with the empty subset gives
$$
 \|\bar V\|_{\mathrm{HS}}^2=|G|^{-1}\sum_s Y(s)\le(1+9e)C^2/M. \tag{9}
$$

## 6. The actual projection estimate

Clip $B_sB_s^*$ to eigenvalues at most one, writing the resulting positive operator on the rows as $H_s$. Then $H_s\le P_s$ and $H_s\le R V_s R$ because $0\le J\le I$ on $X$. Its trace equals $C-\operatorname{tr}(I-B_s^*B_s)_+$, including zeros on the source side. The decomposition
$$
 I-B_s^*B_s=(I-J)+J(I-L^*L)J+JL^*U_s^*(I-R)U_sLJ
$$
and (8) show $\operatorname{tr}H_s\ge(1-4e)C$. Here the positive-part trace is the supremum of trace pairing against positive contractions, and the last summand is positive with trace at most (8). This proves row positivity and $\mu\le1$ without dividing by the row dimension beforehand.

Put $\xi=C/D$. Compression contracts Hilbert–Schmidt norm and positive ordering increases the sum of squared eigenvalues. By (9), $D\le M$ and the trace bound,
$$
 \|\bar H-\xi I\|_{\mathrm{HS}}^2
 \le (1+9e-2(1-4e)+1) C^2/D=17 e C^2/D. \tag{10}
$$
On every unit eigenvector of $\bar P$ with eigenvalue below $\alpha\xi$, the diagonal discrepancy of $\bar H$ from $\xi I$ has absolute value at least $(1-\alpha)\xi$. Summing squares proves (1).

In Petersson orthonormal coordinates on the rows use the matrix of the actual projected map composed with the range restriction of the full ramifying operator in any full-column basis. This is a $D$ by $C$ matrix with exactly the stipulated range. Use its orthogonal range projection and the high spectral projector of $\bar P$ for eigenvalues at least $C/(4D)$. These matrices are Hermitian idempotents with the required ranges. Their average dominates $C/(4D)$ times the high projector. The missing dimension is at most $32D/b^4\le 2D/b^2$, proving `SourceSpectralCoverage`. The physical isotypic variant with its own transfer follows.

## 6A. The physical isotypic certificate

Here use also the first-arrow formula and triangle of N/Exchange/TriangleArrows, descent in N/Exchange/TriangleNorms and the level identification in N/Exchange/ChainNorms, where N denotes New. The counting argument is a weakened form of Orbital §6.1. We propagate a condition number, which avoids identifying any phase in the scalar multiplying the chain pairing.

In this subsection let $m=\mathcal D.m$ count arrows. Write $T=\Theta_1$ on the rows, with Petersson inner product on the source. We claim
$$
 0<\lambda_{\min}(T^*T),\qquad
 \frac{\lambda_{\max}(T^*T)}{\lambda_{\min}(T^*T)}\le16/9. \tag{11}
$$
Consider the triangle at Boolean false, twist one. The first arrow in every row has source and target ranks $r$ and $6r$ by the grid count and $\mathcal D.t=5r$. The magnitude bounds give $10000\le m\le r$ and $[E:\mathbf Q]=2f\le r^3$. For example, with $X=\log x$ and $\ell=\log b$ as in Rows §1, $\log(2f)\le11 X+\log 2+P.c+(\log\ell)/5\le15 X$.

In the Rallis sum of §6A's first-arrow formula let $A$ be the complement of the conjugate closure of the triangle modulus places. Use the actual representatives $g$ of the cosets modulo the group integral at $A$, from Lib/SiegelWeil/RallisInner/SharpData. They are supported at $A$, which is stable under conjugation. Each coset is determined by the lattices $L'_w=g_w L_w$, where $L_w=\mathcal O_w^r$. Indeed equality of the lattices makes the relative element integral invertible at $A$. Put $I_w=L_w\cap L'_w$ and let $q_w^{a_w},q_w^{b_w}$ be its indices in $L_w,L'_w$. These exponents have finite support. By the multiplier norm and inversion formulas of Lib/Weil/Construction/FiniteMultiplier applied to $g$ and $g^{-1}$,
$$
 \prod_w q_w^{a_w}=\prod_w q_w^{b_w}=\|\mathrm{finMultiplier}(g)\|^2.
$$
The index with $g^{-1}L_w$ in place of $L'_w$ computes the second product by applying $g$. Thus the vacuum coefficient at $g$ has absolute value $\prod_w q_w^{-3r(a_w+b_w)/2}$ since the character is unitary.

There are at most $q_w^{r(a_w+b_w)}$ choices of $L'_w$ for these lengths. Use any composition series of lattices down from $L_w$ to $I_w$ and up to $L'_w$. Each index-$q_w$ sublattice corresponds to a residue hyperplane and each index-$q_w$ superlattice to a residue line in the inverse-uniformizer lattice modulo the present lattice. Each step therefore has at most $q_w^r$ choices. Ignoring compatibility across places and omitting the all-zero tuple, the absolute sum of coefficients away from the identity coset is at most
$$
 \prod_w(1-q_w^{-r/2})^{-2}-1\le(1-s)^{-2}-1\le8s\le1/(4m),
 \qquad s=\sum_w q_w^{-r/2}.
$$
For rigor, bound any finite subsum first on the union of its supports. Every finite product of the factors $1-q_w^{-r/2}$ is at least $1-s$. There are at most $[E:\mathbf Q]$ places over each rational prime, so $s\le4 r^3 2^{-r/2}$ using $\sum_{j\ge2}j^{-2}\le1$. This is below $1/2$ and $128r^4\le 2^{r/2}$ for $r\ge10000$, by the value at $10000$ and the ratio of successive terms.

Let $j_i$ be the base isometries, $a_{i,h}$ the upward arrows, $d_{i,h}$ the descending arrows and $w_h$ the order weights. Define the positive first-arrow operator by
$$
 \langle x,S_i y\rangle=w_0\langle a_{i,0}j_i x,a_{i,0}j_i y\rangle.
$$
It is invertible by the injectivity in the length-one law. The identity coset representative is integral at $A$ and trivial away from it. Its translation fixes the base since every chosen level place lies in the modulus, and its coefficient has norm one. The other translations are unitary in the ambient space. The Rallis sum therefore gives $\|S_i-c_i I\|\le |c_i|/(4m)$, with $c_i$ the common scalar including the residue denominator and the identity coefficient. In particular $c_i\ne0$ on this nonzero base. Put $\delta=1/(4m)$. Singular values give $\mathrm{cond}(S_i)\le(1+\delta)/(1-\delta)$.

For the length-$h$ weighted chain $W_{i,h}$ on the base, including $j_i$, put $G_{i,h}=W_{i,h}^*W_{i,h}$. At $h=0$ it is the identity. All these Gram operators are invertible by the source chain injection. The length-one relation reads $d_{i,0}a_{i,0}j_i x=j_{i+1}S_i x/w_0$. Thus the first relation of weightedChain_descent gives $d_{i,h}W_{i,h+1}x$ equal to a fixed nonzero scalar times $W_{i+1,h} S_i x$. The scalar on the descent side before solving cannot be zero since the shorter chain and $S_i$ are injective. The second relation, valid for Boolean false, gives
$$
 \langle W_{i,h+1}x,W_{i,h+1}y\rangle
 =w_h\kappa\,\langle d_{i,h}W_{i,h+1}x,W_{i+1,h}y\rangle.
$$
Consequently $G_{i,h+1}$ is a nonzero scalar times $S_i G_{i+1,h}$. Submultiplicativity of the condition number gives
$$
 \mathrm{cond}(G_{0,m})\le ((1+\delta)/(1-\delta))^m
 \le (1-m\delta)^{-2}=16/9 .
$$
Here $1+\delta\le(1-\delta)^{-1}$ and Bernoulli gives the last bound. The level formula for the pairing of iotaAtLevel identifies $T^*T$ with the compression of this Gram operator to the rows times the positive level index and weight dimension. Compression preserves the lower and upper Rayleigh bounds. This proves (11).

Now use the image Hilbert space of $T$, and write $\widehat P_s$ for its orthogonal projection onto $T\operatorname{ran}P_s$. For $a,b_*$ the extremal eigenvalues of $T^*T$ in increasing order,
$$
 \widehat P_s\ge b_*^{-1}TP_sT^* .
$$
The right side is a positive contraction supported on that range. Take the Petersson high subspace at $C/(2D)$, of codimension at most $72eD$ by (1). For its projection $P_H$ all nonzero eigenvalues of $TP_HT^*$ are at least $a$ by compression to $H$. Hence at least $\dim H$ eigenvalues of $\overline{\widehat P}$ are at least $(9/32)C/D$.

By N/Seesaw/GradingsOfY, iota_principalRep, the action $T U_s T^{-1}$ on the image is the final-level translation. The algebraic-form identification and the level pairing formula make it unitary, as they identify this action with right translation and the pairing with a fixed positive multiple of Petersson. By the range equality in §4 these operators transport $\widehat P_1$ to $\widehat P_s$ by conjugation. Decompose the image as an orthogonal sum $\bigoplus_\pi V_\pi\otimes\mathbf C^{m_\pi}$ of inequivalent unitary types of dimensions $d_\pi$. Schur's lemma on each copy-to-copy slice shows the average is block diagonal, with blocks
$$
 I_{d_\pi}\otimes\operatorname{Tr}_{V_\pi}((\widehat P_1)_{\pi\pi})/d_\pi .
$$
Indeed the equal-type slices retain their traces. Diagonalize each unnormalized partial trace in the multiplicity factor. Its eigenvalues $\lambda_{\pi,j}$ are the sums over the $d_\pi$ corresponding diagonal entries of $\widehat P_1$. Pull these coordinates back by $T$. The pairing is exactly the required physical pairing, and
$$
 \sum_\pi d_\pi\#\{j:\lambda_{\pi,j}<d_\pi C/(4D)\}\le72 eD\le2D/b^2.
$$
Together the matrices, coordinates and eigenvalues give the stated isotypic alternative in S3/Targets.

## 7. Sampling without replacement

The next argument applies to any family of orthogonal projections. Let $Z$ project onto the complement of the ranges chosen so far and $Z'$ onto the new complement on choosing the next unused member uniformly. Then $Z'\le Z(I-P_s)Z$ since the latter is a positive contraction equal to the identity on the new complement. Every previously used $P_s$ has $ZP_sZ=0$. Consequently
$$
 \mathbb E[Z'\mid Z,\text{ past}]\le Z(I-\bar P)Z.
$$
Write $A=I-\bar P$. For every integer $a\ge0$ one has $\operatorname{tr}(A^a Z A Z)\le \operatorname{tr}(A^{a+1}Z)$. In an eigenbasis of $A$ the difference right minus left equals
$$
 \tfrac12\sum_{i,j}(\lambda_i^a-\lambda_j^a)(\lambda_i-\lambda_j)|Z_{ij}|^2\ge0
$$
using $Z^2=Z$. Iterating the conditional estimate with the powers $a=0,1,\ldots,T-1$ backwards gives the first inequality of (2). In particular noncommuting projections require no independence approximation.

By eigenvalue monotonicity $\operatorname{tr}(I-\bar P)^T\le\operatorname{tr}(I-\bar H)^T$. Write $z_i$ for the eigenvalues of $\bar H$ and $x=D^{-1}\sum_i z_i\in[\mu,1]$. Their variance is at most $17 e\xi^2$ by (10), since centering at the mean minimizes squared error. For $f_T(y)=(1-y)^T$, $T\ge2$,
$$
 f_T(y)\le f_T(x)+f_T'(x)(y-x)+(y-x)^2/x^2,\quad 0\le y\le1 .
$$
Indeed the integral Taylor remainder divided by $(y-x)^2$ is nonincreasing in $y$ because $f_T''$ is nonincreasing. At $y=0$ it equals $(1-f_T(x)+xf_T'(x))/x^2\le x^{-2}$. The case $T\le1$ is immediate. Average to obtain (2) since $17/(1-4e)^2\le18$.

For an explicit selection let $\ell=\log b$ and $h=2\ell-\log(1.999)$. Use
$$
 T=\min\{|G|,\lceil h/[-\log(1-\mu)]\rceil\}
$$
when $\mu<1$, and $T=1$ otherwise. If the size cap shortens the list, the complement is exactly $\ker\bar P$ and has fraction at most $32 e$ by (1). Otherwise (2) gives mean missing fraction at most $1.999/b^2+18/b^4\le2/b^2$. Thus some list meets the stronger rank target and at least half the lists meet the original $4/b^2$ loss by Markov's inequality.

For the price, $-\log(1-\mu)\ge\mu/(1-\mu/2)$ by convexity of $1/(1-z)$ on $[0,\mu]$. Hence $T\mu\le(1-\mu/2)h+\mu\le h$ since $h>2$. This also holds at $\mu=1$. Therefore
$$
 T\xi\le h/(1-4e)\le 2\ell-.69 .
$$
For the last inequality use $\log(1.999)>.692$ from the positive series for twice the inverse hyperbolic tangent of $999/2999$, and $8b^{-4}\log b\le8b^{-3}$. This proves `ExactEnough` with the claimed margins.

More generally, for any target missing fraction $a\in(0,1)$, a subset size $T$ below the cap gives failure probability at most $[(1-\mu)^T+18e]/a$. At the cap use the deterministic $32e$ loss. Hence any other test on the same random sets with failure probability below one minus this bound can be met simultaneously. For the aggregate tolerance $a=2/(b x_1^2)$ and $\log x_1\le10^{-6}\log b$, taking $h=\log(bx_1^2)$ gives a successful set with $T C\le1.02D\log b$, since $18e\le1/(b x_1^2)$, $32e\le a$ and $h/(1-4e)\le1.02\ell$.

## 8. Exact short-family handoff and limitations

For the narrow retained-normalization branch only, take the permitted `Data.short_forms` on this same datum. It provides one rational scalar $q>0$ and a spanning set of integral ramified columns with the stated common bound at every translate and automorphism. Among their images under $q\,\mathrm{projectedPoincare}(s)$ for the chosen $s\in t$, select a basis of the span once over $\mathbf C$. Its size is $n(t)$ since the scalar is nonzero. The all-family index conclusion applies to this very basis with $\delta=T C\,\mathcal D.\mathrm{budget}$. This is within the required $5D\log(1+b^2)\mathcal D.\mathrm{budget}$. For each automorphism the level-form pairing is a positive semidefinite Gram matrix on transformed values. The diagonal bounds and Hadamard give
$$
 \operatorname{covolumeSq}(\Theta_1\circ y,\sigma)\le
 \exp\big(n(t)(\mathrm{mainHeight}-\mathcal D.m\cdot\mathrm{remainder}+\ell\,\mathcal D.\mathrm{budget})\big).
$$
No complex automorphism was assumed unitary. This supplies the original `ExactShort` proposition in S3.12 **with the retained short-form theorem**. Omitting that theorem leaves (1), (2) and the original enough-forms statement unchanged. For strict S34+ the same argument must instead receive the independent selected ordinary bound and index on these chosen images. Neither (1) nor (2) supplies that local arithmetic.

The proof above uses none of the historical values for spread, row positivity, enough forms, the packaged short-family existence theorem, long forms, star or the prime endpoint. It bypasses the named F2 subgroup-trace result and the unrestricted positive-type estimate. This source-level dependency description should be tested on a future actual graph, including all new proof bodies. In particular the restricted estimate (7) can reintroduce substantial historical work. There is no inferred net reduction from counting deleted roots.



## 9. Finite checks

Run `python3 -B check_coverage.py` with SymPy. Seven examples compare exact Fourier totals against direct enumeration of 39,531 two-sided matrices. Five more compare one-sided sums, change-of-direction exceptional counts and the normalized absolute-mass bound. Some small groups fall outside the size assumptions for (3) and test just the intermediate identities and estimates. Separate rational tests cover all 23 subset sizes across three families of projections, with 677 instances of the weighted trace comparison, 1,656 Taylor inequalities and endpoint scalar checks. The output was identical under Python optimization. These checks test finite steps only. The retained automorphic and arithmetic inputs require the source proofs.
