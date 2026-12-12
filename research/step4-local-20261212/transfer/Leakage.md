# Counting right-hand zeros by a positive matrix derivative

The [abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) uses common projections, tensor powers and ranks of discrepancies in §§6–8, especially (7.1) and (8.4)–(8.6). Here the analogue of its common projection is truncation to the first $N$ Taylor coefficients. A discrepancy with a unitriangular normalization has displacement rank at most one. Its ordinary singular values describe the obstruction in Prediction. A derivative of one real determinant at a prescribed moving argument converges to the **integer number of right-hand zeta zeros**, with infinity allowed. This replaces a small unknown limit by a gap of at least two. The proof uses no conclusion of either the abc or the Dedekind preprint.

## 1. Statement

Use the function and notation of [Prediction](../local/proofs/Prediction.md),
$$
 a=10,\qquad z=\frac{w-a}{w+a},\qquad s=\tfrac12+w,\qquad
 F(z)=\frac{s-1}{s}\zeta(s)=\sum_{j\ge0}f_j z^j .
$$
We have $F\in H^2(\mathbb D)$ and $f_0>0$. Write $\sum g_jz^j$ for the **formal** reciprocal. Each finite coefficient exists without any hypothesis about the disk zeros. Form the array with $N$ columns in $\ell^2(\mathbb N_0)$,
$$
 L_N(i,j)=\sum_{k=0}^j f_{i+k+1}g_{j-k},\qquad i\ge0,\quad 0\le j<N.
$$
Write $s_1(N)\ge\ldots\ge s_N(N)\ge0$ for its singular values. Put $s_j(N)=0$ for $j>N$. No infinite determinant is needed. The entries of $L_N^*L_N$ can equivalently be obtained from the finite prediction matrix as in §2. Define
$$
 \begin{aligned}
 P_N(t)&=\frac1{2N}\log\det(I_N+e^{-2Nt}L_N^*L_N),\\
 t_N&=\frac{\log^3(N+1)}N,\qquad
 B_N=-P_N'(t_N)
 =\sum_{j=1}^N\frac{s_j(N)^2}{\exp(2\log^3(N+1))+s_j(N)^2}.
 \end{aligned}
$$

For the nontrivial zeros $\rho$ of $\zeta$ with $\Re\rho>1/2$, count each with multiplicity and write $\lambda=(\rho-1/2-a)/(\rho-1/2+a)$. List the numbers $\alpha_j=-\log|\lambda|$ in decreasing order, repeating multiplicities and padding by zeros if necessary. They are summable by Prediction (5). Then
$$
 \begin{aligned}
 \lim_{N\to\infty}\frac1{2N}\log(1+s_j(N)^2)&=\alpha_j
           &&\text{for each fixed }j,\\
 P_N(t)&\ \longrightarrow\ \sum_{j\ge1}(\alpha_j-t)_+
           &&(t\ge0),\\
 \boxed{\displaystyle\lim_{N\to\infty} B_N
   =\#\{\rho:\Re\rho>1/2\}}
           &\ \in\{0,2,4,\ldots\}\cup\{\infty\}.
 \end{aligned} \tag{1}
$$
In the count only nontrivial zeros are meant. In fact with $l=\log(N+1)$ there is the unconditional bound
$$
 B_N\le\#\{j:\alpha_j>t_N/4\}+\exp(-l^3+O(l^2))
       =O\left(\sqrt{N/\log N}\right). \tag{2}
$$
If the number of right zeros is finite, the absolute error of $B_N$ from that number is $\le\exp(-l^3+O(l^2))$ for all sufficiently large $N$. The threshold for this assertion may depend on the sites. In particular
$$
 \liminf_{N\to\infty} B_N<2
 \quad\Longleftrightarrow\quad D=0
 \quad\Longleftrightarrow\quad \mathrm{RH}. \tag{3}
$$
The strict upper in (3) remains unproved. Quantitative sparsity (2) is insufficient.

## 2. Common projection and exact minor identity

Let $E_N$ be the polynomials of degree less than $N$, $\Pi_N$ their orthogonal projection in $H^2$, and $S$ the unilateral shift. Multiplication by $F$ maps $E_N$ into $H^2$. Its first $N$ coordinates form the lower triangular matrix $A=\Pi_N M_F|_{E_N}$, invertible with determinant $f_0^N$. Its normalized section is
$$
 M_F A^{-1}x=x+z^N R_N x,\qquad x\in E_N.
$$
For $x=z^{N-1-j}$ we have $A^{-1}x=z^{N-1-j}\sum_{h=0}^j g_hz^h$. Comparing coefficients gives $R_N=L_N J_N$ where $J_N$ reverses the order of the coordinates. Consequently, with $T_N$ the prediction Gram and $\Delta_N=\det T_N$,
$$
 I_N+R_N^*R_N=A^{-*}T_N A^{-1},\qquad
 \frac{\Delta_N}{f_0^{2N}}=\det(I_N+L_N^*L_N)
 =\sum_{k=0}^N\|\wedge^k L_N\|_{\rm HS}^2. \tag{4}
$$
The last identity follows by summing the elementary symmetric functions of the squared singular values. Every term is nonnegative. For real $F$ the Gram conventions agree without a transpose. The exact displacement equation, with column $-1$ interpreted as zero, is
$$
 L_N(i,j)-L_N(i+1,j-1)=f_{i+1}g_j . \tag{5}
$$
Thus the displaced array has rank at most one even when the determinant has exponential growth.

Take any finite selection of $m$ disk zeros, counting no more than each multiplicity. Let $K$ be the span of their evaluation and derivative kernels, starting at derivative order zero and ending one before the selected multiplicity at each site. Hermite interpolation gives dimension $m$. Let $Q$ denote the orthogonal projection onto $K$. Its orthogonal complement consists of the functions vanishing to the prescribed orders and is $S$-invariant. Thus $QS=VQ$ with $V=QS|_K$. On the quotient described by evaluation and derivative data multiplication by $z$ is triangular with the selected sites on the diagonal. Hence $V$ is invertible, with determinant their product.

The normalized section is divisible by $F$, so its image has zero projection on $K$. Therefore
$$
 QR_N=-V^{-N}Q|_{E_N},\qquad
 Q\Pi_N|_K=I_K-V^N V^{*N}.
$$
The second equality uses $\Pi_N=I-S^N S^{*N}$. Multiplying out gives the exact compressed identity
$$
 Q(I+R_NR_N^*)|_K=V^{-N}V^{-*N}.
$$
Its determinant is $\prod_{\lambda\ {\rm selected}}|\lambda|^{-2N}$. By the variational bound for the determinant of a positive compression, applied to the first $m$ sites in the ordered list,
$$
 \prod_{j=1}^m(1+s_j(N)^2)\ \ge\ \exp\left(2N\sum_{j=1}^m\alpha_j\right). \tag{6}
$$
This remains valid for $m>N$ using the additional unit eigenvalues. Padding the site list by zeros in the exponent also preserves the inequality. In particular (6) gives $P_N(t)\ge\sum_j(\alpha_j-t)_+$ at every $t>0$ by taking the number of $\alpha_j>t$ and using $1+e^{-2Nt}s^2\ge e^{-2Nt}(1+s^2)$. At $t=0$ take the supremum over finite selections.

## 3. The exact source of high singular values

Identify a column with its power series in the row variable $z$. The columns $L_j$ of the infinite array have the generating function, initially near $u=0$,
$$
 \sum_{j\ge0}L_j(z)u^j
 =\frac{F(z)-F(u)}{(z-u)F(u)}
 =:\mathcal K(u)(z).
$$
Indeed the divided difference before division by $F(u)$ is $\sum_{k\ge0}u^k (S^*)^{k+1}F$. This converges in $H^2$ for $|u|<1$ and has norm at most $\|F\|_2/(1-|u|)$. Thus $\mathcal K$ is $H^2$-valued and meromorphic in the disk, with poles only at zeros of $F$ and of at most their multiplicities.

For any radius $r<1$ missing the zeros, deform the Cauchy coefficient contour to $|u|=r$. At a pole of order at most $b$ the residues for **all** columns belong to the span of the at most $b$ negative Laurent coefficient vectors there. It follows that
$$
 L_N=U_N+W_N,\qquad
 \operatorname{rank} U_N\le m(r):=\#\{\lambda:|\lambda|<r\},
 \qquad
 \|W_N\|_{\rm HS}
 \le\sqrt N\,r^{-N}\frac{\|F\|_2}{1-r}\max_{|u|=r}|1/F(u)| .
 \tag{7}
$$
Here $U_N$ is the signed residue contribution. No bound on a residue or a zero separation is required.

For fixed $j$ and $\tau>\alpha_j$ avoiding the list, set $r=e^{-\tau}$. Then $m(r)<j$. The rank approximation in (7) bounds $s_j(N)$ by $O_r(\sqrt N\,e^{N\tau})$. Letting $\tau\downarrow\alpha_j$ gives the upper limit in (1). The matching lower limit follows by applying (6) to the first $j$ and subtracting the individual upper limits for the first $j-1$.

For fixed $t>0$ choose $0<\tau<t$ avoiding the list. The part of $P_N(t)$ past $m(e^{-\tau})$ tends to zero by (7), the singular value bound and $\log(1+y)\le y$. The first finitely many terms give the second limit of (1). At $t=0$ it follows from (4) and the prediction identity $\lim_N(2N)^{-1}\log(\Delta_N/f_0^{2N})=D$. At a fixed argument not equal to an $\alpha_j$ the same argument gives $-P_N'(t)\to\#\{j:\alpha_j>t\}$ for $t>0$. Taking $t=t_N\downarrow0$ requires the uniform estimate below.

## 4. A contour approaching the boundary

We use the elementary growth estimate (3) in Prediction and the local Jensen and Harnack argument from its §5. We give the needed uniform variant. For $1/2\le\Re s\le2$, take the disk centered at $2+i(k+1/2)$ of radius $15/8$ with $k\le\Im s\le k+1$ and $k\ge0$, using conjugation for the lower half. Formula (3) there bounds $|(s-1)\zeta(s)/s|$ by $9(k+5)$ on the disk, with center modulus at least $1/4$. Jensen counts $O(\log(k+5))$ zeros in radius $7/4$. Removing their disk Blaschke factors leaves a nonvanishing quotient. Harnack applied to the log upper bound minus its log modulus bounds the negative logarithm of this quotient by $O(\log(k+5))$ in radius $8/5$. This includes the whole rectangle in question. Each removed factor is bounded below by the distance to its zero divided by $4$. Thus at points of distance at least $\varepsilon\le1$ from all zeros,
$$
 \log^+|1/F(z)|\ll \log(5+|\Im s|)\,(1+\log(1/\varepsilon)).
 \tag{8}
$$
For $\Re s\ge2$ an absolute upper for the reciprocal follows from the Euler product. These same disks and reflection give the elementary count $O((1+T)\log(5+T))$ for all right zeros through absolute height $T$.

Write $h=t_N=l^3/N$. For a right site $w=\delta+i\gamma$,
$$
 \alpha=\tfrac12\log\left(1+\frac{40\delta}{(10-\delta)^2+\gamma^2}\right)
 \le 10/\gamma^2 .
$$
Hence the number of $\lambda$ with $|\lambda|\le e^{-h/8}$ is $O(h^{-1/2}\log(1/h))=O(\sqrt{N/\log N})$ as $N\to\infty$. Remove intervals of radius $N^{-3}$ about the moduli of all these sites from $[e^{-h/2},e^{-h/4}]$. Their total length is $o(h)$, while the interval length is asymptotic to $h/4$. Choose any remaining $r$ in its interior. All other moduli are at distance $\gg h$ from this interval.

On $|u|=r$ the inverse conformal map gives $|\Im s|=O(1/h)$ and $\Re s-1/2\ge a(1-r)/(1+r)\gg h$. Thus left and line sites are at least this far away. The distance in the $s$ plane to any right zero is
$$
 \frac{2a|u-\lambda|}{|1-u|\,|1-\lambda|}\ge (a/2)N^{-3}.
$$
It follows from (8) that the maximum reciprocal on this circle is at most $\exp(O(l^2))$. Equation (7) now gives
$$
 m(r)\le\#\{j:\alpha_j>h/4\},\qquad
 \|W_N\|_{\rm HS}\le\exp(l^3/2+O(l^2)).
$$
The first $m(r)$ contributions to $B_N$ are at most one each. Every later singular value is at most $\|W_N\|_{\rm HS}$, so the remaining sum is at most $N\|W_N\|_{\rm HS}^2 e^{-2l^3}$. This proves (2).

Each fixed $j$ with $\alpha_j>0$ contributes $1-O(\exp(-2N\alpha_j+o(N)))$ by §3. If there are infinitely many such $j$, the lower limit is infinite by taking arbitrarily many fixed indices. If there are $m$ of them, the count in (2) is eventually exactly $m$, and the first $m$ estimates give the claimed error, including $m=0$ by the upper bound alone. Conjugation and absence of real zeros prove (3).

## 5. What a discrepancy-rank argument would have to improve

Equation (4) has no cancellation between exterior degrees. For every fixed $k$ the log norm of the $k$th exterior power of the normalized section, divided by $N$, tends to $\alpha_1+\cdots+\alpha_k$ by (1). Already a single nonzero exponent gives a positive limit. Even an estimate on **all but a bounded number** of the singular directions can miss it.

For an exact model retaining conjugation and reciprocal symmetry choose $w=\delta+i\gamma$ with $0<\delta<1/2$ and $\gamma$ arbitrarily high, and put $\lambda=(w-a)/(w+a)$. Replace $F$ by
$$
 F_{\rm ex}(z)=(1-z/\lambda)(1-z/\bar\lambda)(1-\lambda z)(1-\bar\lambda z).
$$
It has real coefficients, $F_{\rm ex}(0)=1$, and $F_{\rm ex}(z)=z^4F_{\rm ex}(1/z)$. Its four zeros correspond to the centered quartet $\pm\delta\pm i\gamma$. The array (5) has displacement rank one and the array itself has rank at most four, since $f_j=0$ above degree four. Yet $B_N\to2$ by the finite-pole calculation. Indeed (7) can use any fixed circle between $|\lambda|$ and one for the two leading directions, and a circle of radius $1-1/N$ for the polynomially bounded remainder. Also (6) forces normalized determinant growth at least $|\lambda|^{-4N}$.

This example does not have zeta's Euler product or its full functional equation. It rules out a deduction merely from small rank, the exact displacement, reciprocal root pairing and a high initial gap. The *abc* argument also has local arithmetic savings and a simultaneous decoding identity. Neither is supplied here for the positive matrix. The unresolved step is an upper on the exceptional directions themselves, such as (3), for the actual fractional-part input of Prediction.

## 6. Resolving the equality case at two

For a single right site $w=\delta+i\gamma$ and its conjugate, with disk coordinate $\lambda$ and $\alpha=-\log|\lambda|$, the two normalized evaluation kernels have overlap in modulus
$$
 c=\frac{1-|\lambda|^2}{|1-\lambda^2|}
   =\frac{\delta}{\sqrt{\delta^2+\gamma^2}} .
$$
Let $B_N(h)$ mean the sum defining $B_N$ with $t_N$ replaced by $h\ge0$. For $N\ge2$,
$$
 B_N(h)\ \ge\ 2-2(1+2\delta^2/\gamma^2)e^{-2N(\alpha-h)}
       + \sum_{j=3}^N \frac{s_j(N)^2}{e^{2Nh}+s_j(N)^2}.       \tag{9}
$$
Indeed, the two largest eigenvalues of $I+R_NR_N^*$ dominate those of its compression in §2. For each of these two directions the missing fraction is at most $e^{2Nh}/(1+s_j^2)$. The sum of the two reciprocal eigenvalues of the compression is $\|V^N\|_{\rm HS}^2$. The adjoint $V^*$ acts diagonally on the normalized kernels with eigenvalues $\bar\lambda,\lambda$. Change the phase of one kernel to make the Gram off-diagonal $c$. Multiplying the diagonal matrix of powers, its adjoint and the Gram and inverse Gram factors in the trace gives
$$
 \|V^N\|_{\rm HS}^2
  =2|\lambda|^{2N}\frac{1-c^2\cos(2N\arg\lambda)}{1-c^2}
  \le 2|\lambda|^{2N}(1+2\delta^2/\gamma^2).
$$
This proves (9). In particular $B_N(h)\le2-\varepsilon$ excludes every such pair with $|\gamma|\ge1$ and $\alpha>h+\log(3/\varepsilon)/(2N)$.

There is an exact one-sided integer limit. If there are $m<\infty$ right zeros with multiplicity, then eventually
$$
                      m<B_N<m+1.                             \tag{10}
$$
The upper follows from §4. When $m>0$ the first $m$ deficits sum to $O(e^{-c_m N})$ for some $c_m>0$ by §3. For $m=0$ the sum is empty. The next singular value squared is at least $c'_mN$ for large $N$ by [Matrix §5](Matrix.md), since $I+R_N^*R_N$ is exactly its $G_N$. Its contribution is therefore at least $c'_mN/(e^{2Nt_N}+c'_mN)$, larger than the total deficit eventually. This also proves (10) at zero. If there are infinitely many right zeros the count diverges by §4.

Thus even **$B_N\le2$ for arbitrarily large $N$** is equivalent to RH. In contrast, the bare assertion $\liminf B_N\le2$ does not by itself distinguish zero from two in the counting formula. For a finite count, $\lfloor B_N\rfloor$ eventually equals that exact count. The point of the extra direction is to decide on which side of an integer the finite values lie.

## 7. A single determinant using only the initial coefficients

The decision problem can omit even the full Gram matrix. Set
$$
 C_N=\sum_{j=0}^{N-1}|g_j|^2,\quad
 d_N=\max(41,\lceil\log_2(N+1)\rceil),\quad H_N=2^{d_N^3},
 \qquad
 \mathcal D_N=\det(AA^*-H_N^{-1}e_0e_0^*).
$$
Here $A$ is the triangular matrix of §2 and $e_0$ is its first coordinate vector. The symbols $d_N,H_N$ are local to this section. Only $f_0,\ldots,f_{N-1}$ are needed. They are the initial Taylor coefficients of the single analytic germ at $s=21/2$ in the coordinate of §1. Equivalently [Prediction §2](../local/proofs/Prediction.md) gives them by scalar products of real vectors. Compute $g_0=1/f_0$ and $g_j=-f_0^{-1}\sum_{k=1}^j f_kg_{j-k}$. Then
$$
 \frac{\mathcal D_N}{f_0^{2N}}=1-C_N/H_N,\qquad
 \frac{e^{2N\alpha_1}}{40N^2}\le C_N
 \le e^{2N\alpha_1+2+2\Lambda_N},\qquad
 \Lambda_N=(23+15\log(2N))\log(576\sqrt N).                  \tag{11}
$$
Here $\alpha_1=0$ for an empty list. The identity follows by congruence with $A^{-1}$ and $A^{-1}e_0=(g_j)_{j<N}$. For the lower, $\|A^{-1}\|\le\sqrt{NC_N}$ by summing squared column norms and $\|M_F|_{E_N}\|\le\sqrt{40N}$. Equation (6) at rank one, or the trivial lower one for the normalized section, now gives $e^{N\alpha_1}\le\|M_FA^{-1}\|\le\sqrt{40}N\sqrt{C_N}$. For the upper use the circle argument in [Matrix §1](Matrix.md) at rank one with no removed zeros, which gives $\|A^{-1}\|\le e^{N\alpha_1+1+\Lambda_N}$.

Consequently $\mathcal D_N/f_0^{2N}$ tends to **one** if RH holds and to **minus infinity** otherwise. In particular
$$
 \boxed{\quad\mathrm{RH}\quad\Longleftrightarrow\quad
      \mathcal D_N\ge0\ \text{for arbitrarily large } N.\quad}  \tag{12}
$$
A singular equality is harmless. The congruent matrix is the identity minus one outer product, so the determinant sign is also an exact positive semidefiniteness test. A passing index bounds $\alpha_1$ by $(\log H_N+\log(40N^2))/(2N)$.

There is a large **finite** positive range. With the verified height $H=3\cdot10^{12}$ of [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2), [Prediction §7](../local/proofs/Prediction.md) gives $\alpha_1\le10/H^2$. It follows that
$$
 1\le N<2^{97}\quad\Longrightarrow\quad
 \mathcal D_N/f_0^{2N}>1-\exp(-0.06d_N^3)>0 .
$$
Indeed, for each integer $41\le d=d_N\le97$,
$$
 20\cdot2^d/H^2+2+2(23+15\cdot0.70(d+1))(6.4+0.35d)<0.63d^3 .
$$
These 57 rational inequalities are checked in [the controls](verify_bridge.py). Apply $N<2^d$, $0.69<\log 2<0.70$ and $\log576<6.4$ in (11). This is an analytic consequence of the height bound, with no numerical construction of the large matrices. It does not extend the verified zero height. The open task is to get the cofinal sign from the actual coefficients without the arithmetic upper.
