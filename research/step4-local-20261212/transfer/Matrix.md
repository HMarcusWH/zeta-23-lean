# Which singular values carry the prediction excess?

Use the notation of [Prediction](../local/proofs/Prediction.md). The argument below proves two effective bounds without any assumption about the positions of zeta zeros. It also explains why discarding a small number of unstable directions, or regularizing a nearly singular compression, can remove all evidence of the excess.

## 1. Finite interpolation

Write $P_N$ for projection onto the first $N$ Taylor coefficients, identified with polynomials of degree less than $N$. Put $L_N(f)=P_N M_f|_{P_N H^2}$, a lower triangular convolution matrix with diagonal $f(0)$. These matrices multiply exactly. Use ordinary column Gram matrices. For the real Taylor coefficients of $F$ this gives exactly $T_N$ of [Prediction §1](../local/proofs/Prediction.md).

For $E_N=F P_N H^2$ put
$$
 J_N=M_F L_N(F)^{-1},\qquad
 G_N=J_N^*J_N=L_N(F)^{-*}T_N L_N(F)^{-1}.
$$
Thus $J_N x$ is the unique element of $E_N$ whose first $N$ coefficients equal $x$. We have
$$
 G_N=I+J_N^*(I-P_N)J_N,\qquad
 G_N^{-1}=P_N P_{E_N} P_N|_{P_NH^2},\qquad
 \det G_N=\Delta_N/f_0^{2N}.
$$
Indeed $P_{E_N}=J_N G_N^{-1}J_N^*$ and $P_N J_N=I$. All entries needed for $G_N$ are ordinary scalar products of the real vectors from Prediction §2, including those with the translates of the target $u$.

List the positive displacements $\eta_j=\log |q(w_j)|$ in decreasing order with multiplicities, padding with zeros if necessary. Equivalently $\alpha_j=-1/q(w_j)$ are disk zeros and $\eta_j=-\log|\alpha_j|$. Let $x_{j,N}=\log\lambda_j(G_N)/(2N)$ with eigenvalues in decreasing order, padded by $x_{j,N}=0$ for $j>N$. Put
$$
 \epsilon_N=\frac{1+\tfrac12\log(40N)+(23+15\log(2N))\log(576\sqrt N)}{N}.
$$
For all $1\le r\le N$,
$$
 \boxed{\quad
 x_{r,N}\le\eta_r+\epsilon_N,\qquad
 \sum_{j=1}^r\eta_j\le\sum_{j=1}^r x_{j,N}
 \le\sum_{j=1}^r\eta_j+r\epsilon_N.
 \quad} \tag{1}
$$
In particular
$$
 x_{1,N}-\epsilon_N\le\rho_*\le x_{1,N}.
$$
The single largest eigenvalue estimates the largest displacement to accuracy $O(\log^2 N/N)$, with no separation or simplicity hypothesis. The complete sequence $(x_{j,N})_j$ converges in $\ell^1$ to $(\eta_j)_j$.

**Proof of the lower estimate.** Let $B_r$ be the finite Blaschke product for the first $r$ disk zeros, taking only those present. Since $E_N\subset B_rH^2$,
$$
 G_N^{-1}\le P_N P_{B_r H^2}P_N|_{P_NH^2}=L_N(B_r)L_N(B_r)^*.
$$
This follows by isometry of multiplication by $B_r$ and triangularity. The matrix on the right is a contraction differing from $I$ by rank at most $r$. Indeed the range of multiplication by one Blaschke factor consists of the functions vanishing at its zero, hence has codimension one. Its determinant is $|B_r(0)|^{2N}=\exp(-2N\sum_{j\le r}\eta_j)$. Compare the $r$ smallest eigenvalues on both sides by the min-max principle.

**Proof of the upper estimate.** Remove only $B_{r-1}$, writing $g=F/B_{r-1}$. The inverse $L_N(B_{r-1})^{-1}$ has at most $r-1$ singular values greater than one by the same rank observation. Since $\|M_F|_{P_N H^2}\|\le\sqrt N\|F\|_2\le\sqrt{40N}$, the $r$th singular value of $J_N$ is at most $\sqrt{40N}\|L_N(g)^{-1}\|$.

Set $R=\exp(-\eta_r-1/N)$. Then $1/g$ is analytic on a neighborhood of the closed disk of radius $R$, and diagonal conjugation by $\operatorname{diag}(1,R,\ldots,R^{N-1})$ gives
$$
 \|L_N(g)^{-1}\|\le R^{1-N}\max_{|z|=R}|1/g(z)|.
$$
To bound this maximum write $w=10(1+z)/(1-z)$ and $s=1/2+w$. For $\Re s\ge2$, $|g|\ge|F|\ge1/4$. Otherwise
$$
 \Re w\ge 10\frac{1-R}{1+R}\ge\frac{5}{2N},\qquad
 |\Im w|^2\le \frac{40\Re w}{1-R^2}\le120N .
$$
For $k=\lfloor |\Im w|\rfloor$ use the disk and local zero factors of Prediction §5, reflected for negative ordinates. Its estimates hold throughout $1/2\le\Re s\le2$ in this unit interval, since distances to the center are still at most $\sqrt{5/2}$. With $L_k=\log(36(k+5))\le\log(576\sqrt N)$ they give
$$
 |F(z)|\ge e^{-23L_k}\prod_{v}\frac{|w-v|}{4},\qquad \#\{v\}\le15L_k,
$$
where $v$ runs over the local centered zeros.

For $\Re v\le0$, $|w-v|\ge 2/N$. For an unremoved right zero, $|\alpha_v|\ge e^{-\eta_r}\ge19/21$ and
$$
 |w-v|\ge 5|z-\alpha_v|\ge5 e^{-\eta_r}(1-e^{-1/N})\ge 2/N.
$$
For a removed local zero its disk Blaschke modulus is $|w-v|/|w+\bar v|$, and division replaces $|w-v|$ by $|w+\bar v|\ge 2/N$. Division by any other removed factor can only increase the modulus. These estimates extend through removable points by continuity. Hence $|g|\ge\exp[-(23+15\log(2N))L_k]$, proving (1).

For fixed $r$, (1) gives $\eta_r-(r-1)\epsilon_N\le x_{r,N}\le\eta_r+\epsilon_N$. The total masses converge by Prediction §1 since $\sum_j x_{j,N}=N^{-1}\sum_{m=1}^N A_m\to D=\sum_j\eta_j$. Nonnegativity and truncation at a fixed large $r$ now give $\ell^1$ convergence.

### A uniform lower estimate at every rank

One can remove the factor $r-1$ from the lower error above, at the price of a small logarithmic addition. Set
$$
 \Lambda_N=(23+15\log(2N))\log(576\sqrt N),\qquad
 e_N=\frac{1+\Lambda_N+\log(4N\sqrt{80N})}{N}.
$$
Then for every $1\le r\le N$,
$$
 \boxed{\eta_r-e_N\le x_{r,N}\le\eta_r+\epsilon_N.} \tag{1a}
$$
The lower bound is automatic when $\eta_r\le2/N$. Otherwise let $B=B_r$, $K=H^2\ominus BH^2$, $Q=P_K$, $S=M_z$ and $V=QS|_K$. Then $\dim K=r$ and $QS=VQ$. Since $P_N=I-S^N S^{*N}$, we have
$$
 QP_N|_K=I_K-V^N V^{*N}.
$$
The nonzero spectra of $P_N Q P_N$ and $Q P_N Q$ agree with multiplicities. Comparing the $r$th smallest eigenvalues of $G_N^{-1}$ and $I-P_N Q P_N$ on the first $N$ coordinates thus gives
$$
 e^{-2Nx_{r,N}}\le\|V^N\|^2.
$$

Put $R'=\exp(-\eta_r+1/N)\le e^{-1/N}$. On $|z|=R'$ every selected zero has disk distance at least $e^{-\eta_r}(e^{1/N}-1)\ge19/(21N)$. Apply the same local estimate as above, this time dividing $F$ by the finite product $C$ for all **unselected** local right zeros. The product may depend on the point $z$. For $\Re s\ge2$ take $C=1$. The argument gives $|F/C|\ge e^{-\Lambda_N}$ there. As $F/(CB)$ has Hardy norm at most $\sqrt{40}$, point evaluation gives
$$
 \max_{|z|=R'}|1/B(z)|\le \sqrt{80N}\,e^{\Lambda_N}.
$$
At a common zero with $C$ use analytic division throughout.

For $|u|<1$ and $B(u)\ne0$, multiplication by
$$
 h_u(z)=\frac{1-B(z)/B(u)}{u-z}
$$
on the quotient by $BH^2$ inverts $uI-V$. Its norm is at most $(1+|1/B(u)|)/(1-|u|)$ by the boundary modulus. Hence the spectrum inside the disk is contained in the selected zeros. It has no point on the circle, since $V$ is a contraction and an eigenvector of unit eigenvalue modulus would have $S$-image in $K$ with exactly the same eigenvalue, impossible for the shift. The Cauchy formula for the matrix power now gives
$$
 \|V^N\|\le (R')^{N+1}\max_{|u|=R'}\|(uI-V)^{-1}\|
 \le e^{-N\eta_r+1}\,4N\sqrt{80N}\,e^{\Lambda_N}.
$$
This proves (1a). In particular all ranks are controlled even if several sites have almost identical moduli.

For example, put $s_j^2=\lambda_j(G_N)-1$ and $B_N(h)=\sum_{j=1}^N s_j^2/(e^{2Nh}+s_j^2)$. For $u\ge1$ and $h>e_N+u/N$ equation (1a) gives
$$
 (1-2e^{-2u})\#\{j\le N:\eta_j\ge h+e_N+u/N\}
 \le B_N(h)
 \le \#\{j\le N:\eta_j>h-\epsilon_N-u/N\}+Ne^{-2u}.
$$
Indeed $s_j^2=e^{2N x_{j,N}}-1$. The two bounds follow according as $x_{j,N}\ge h+u/N$ or $x_{j,N}\le h-u/N$.

## 2. A limitation of regularized determinants

For $0<\delta_N\le1$ let $-(2N)^{-1}\log\delta_N\to\tau\in[0,\infty]$. Then
$$
 \boxed{
 -\frac1{2N}\log\det\big((1-\delta_N)G_N^{-1}+\delta_N I\big)
 \longrightarrow \sum_j\min(\eta_j,\tau).
 } \tag{2}
$$
Indeed each summand lies between zero and $x_{j,N}$, and for fixed $j$ its limit is $\min(\eta_j,\tau)$ by comparison of the two exponential terms. The $\ell^1$ convergence in §1 controls the tail. Thus even a regularization as small as $e^{-\sqrt N}$ always gives zero in (2), regardless of the right zeros. For any diverging sequence $r_N$ the sum of the $x_{j,N}$ with $j>r_N$ likewise tends to zero. A determinant bound permitting an exceptional subspace of growing dimension requires separate control of its contribution.

## 3. A faster scalar estimate

There is also a quantitative bound for the full mass, with a different rate. For $b=\log N\ge24$,
$$
 \boxed{\quad
 0\le A_N-D\le \frac{\log\det G_N}{2N}-D
 \le 20000\,\frac{b^{5/2}}{\sqrt N}.
 \quad} \tag{3}
$$
We give details because bounding individual singular values in (1) and summing the errors would lose the decay. This argument uses the estimates of Prediction §§5–6 and does not use any verified zero height.

### Finite Szegő upper estimate

Write $T_N[W]$ for the ordinary Toeplitz Gram matrix with weight $W$, and $dm=d\theta/(2\pi)$. For real Lipschitz $V$ on the circle, the strong Szegő upper estimate reads
$$
 \frac1{2N}\log\det T_N[e^{2V}]
 \le \int V\,dm +\frac{\mathcal E(V)}N,\qquad
 \mathcal E(V)=2\sum_{j\ge1}j|\widehat V_j|^2 .
 \tag{4}
$$
For completeness, write $\exp(\sum_{j\ge1}c_jz^j)=\sum_{m\ge0}g_mz^m$ with $c_j=2\widehat V_j$ and $g_m=0$ for $m<0$. These series have absolutely summable coefficients by Cauchy–Schwarz and $V'\in L^2$. The squared boundary modulus is $e^{2(V-\widehat V_0)}$. Cauchy–Binet applied to its triangular coefficient matrix gives
$$
 e^{-2N\widehat V_0}\det T_N[e^{2V}]
 =\sum_{\ell(\lambda)\le N}|a_\lambda(c)|^2,
 \qquad a_\lambda(c)=\det(g_{\lambda_i-i+j})_{1\le i,j\le N}.
$$
Here $\lambda$ runs over partitions. Padding with zeros does not change $a_\lambda$. The formal identity
$$
 \sum_\lambda |a_\lambda(c)|^2 t^{|\lambda|}
 =\exp\left(\sum_{j\ge1}j|c_j|^2t^j\right)
$$
proves (4) by letting $t\uparrow1$. To check the identity through degree $m$, temporarily replace $jc_j$ and $j\bar c_j$ by power sums of two sets of $m$ variables $x$ and $y$. They are algebraically independent through index $m$ by the Vandermonde Jacobian. The generating function of $g$ becomes $\prod_i(1-x_i z)^{-1}$. Multiply $\prod_{i,j}(1-x_j y_i)^{-1}$ by $\det(y_i^{m-j})$ and expand in alternating monomials $\det(y_i^{\lambda_j+m-j})$. The coefficients are $a_\lambda(c)$ by expansion in the $g$'s. The Cauchy determinant formula for $((1-x_j y_i)^{-1})$, expanded by geometric series and Cauchy–Binet, gives the same coefficients as $\det(x_i^{\lambda_j+m-j})/\det(x_i^{m-j})$. The corresponding expansion in both alphabets yields the identity upon scaling $y$ by $t$. All terms through degree $m$ have length at most $m$.

### A majorant with a small discarded tail

Set
$$
 M=4b^2,\quad T=\left\lfloor\frac{\sqrt N}{5 b^{3/2}}\right\rfloor,\quad L=\log(36(T+8)).
$$
Thus $T\ge 2$, $5\le L\le b/2$, and $T\ge\sqrt N/(10 b^{3/2})$. Use $t=10\cot(\theta/2)$ and define even functions
$$
 \ell(t)=\log|F(e^{i\theta})|,\quad U(t)=\min(8M,\log(4(1+|t|))),\quad
 \psi(t)=\min(1,(T+1-|t|)_+),
$$
$$
 H(t)=\psi(t)\big(\max(-M,\ell(t))-U(t)\big),\qquad V(t)=U(t)+H(t).
$$
The circle function $V$ is Lipschitz, being constant near $1$ with all its logarithmic singularities clipped elsewhere. By Prediction (3), $|F|\le4(1+|t|)$. Thus $V\ge-M$, and $V\ge\ell$ except possibly where $|F|>e^{8M}$. On this last set $|t|>e^{8M}/8$, so its $|F|^2dm$ mass is at most $1250e^{-4M}$ by Prediction §6. Since $T_N[e^{2V}]\ge e^{-2M}I$, the inequality $\log\det(I+X)\le\operatorname{tr}X$ for $X\ge0$ gives
$$
 \frac{\log\Delta_N}{2N}\le\frac{\log\det T_N[e^{2V}]}{2N}+625e^{-2M}. \tag{5}
$$
On every unit interval $[k,k+1]$ for integral $k\ge0$, Prediction §5 gives
$$
 \|\ell_-\|_{L^2[k,k+1]}\le (23+15\sqrt{14})L_k<80L_k .
$$
Indeed each local logarithm $\log(4/|t-\gamma|)$ has squared integral at most $2\int_0^1\log^2(4/u)\,du<14$. Also $U\le L_k$ there. Consequently,
$$
 \int(V-\ell)\,dm\le 140000e^{-\sqrt{M/15}}
 +\frac{20}{\pi}\sum_{k\ge T}\frac{81L_k}{k^2}
 \le \frac{140000}{\sqrt N}+\frac{1500L}{T}. \tag{6}
$$
The first term uses Prediction (6). For the second, $L_k\le L+\log(k/T)$ when $k\ge T$ and the sum of $k^{-2}\log(k/T)$ is at most $3/T$ by $\log v\le\sqrt v$ for $v\ge1$.

### Energy of the majorant

Parseval on differences, then the Cayley substitution with exact cancellation of the Jacobians, gives
$$
 \mathcal E(V)=\iint\frac{|V(\theta)-V(\phi)|^2}{|e^{i\theta}-e^{i\phi}|^2}\,dm(\theta)dm(\phi)
 =\frac1{4\pi^2}\iint_{\mathbb R^2}\frac{|V(t)-V(u)|^2}{|t-u|^2}\,dtdu .
$$
For $J(f)=\int_0^\infty\int_0^\infty |f(t+h)-f(t)|^2 h^{-2}\,dhdt$, evenness and $t+u\ge|t-u|$ on the first quadrant give $\mathcal E(V)\le(4/\pi^2)(J(U)+J(H))$. We have $J(U)\le40M$ by integrating $\log^2(1+h/(1+t))/h^2$ until the cap in $t$, and using $\int_0^\infty\log^2(1+x)x^{-2}\,dx\le5$.

For $H$, increments $h\ge1/4$ contribute at most $16\|H\|_{L^2(0,\infty)}^2\le16(81L)^2(T+1)$. For smaller increments fix $0\le k\le T$ integral and $t\in[k,k+1]$. The larger segment $[k,k+5/4]$ has distance at most $\sqrt{45}/4$ from the center of the disk in Prediction §5 in the $s$-plane. This is less than $7/4$ by more than $.072$. On this larger segment the positive harmonic function used there is bounded by $48 L_k$ by Harnack. Its gradient is bounded by $2\cdot48L_k/.072$ by the Poisson formula. Each Blaschke denominator contributes at most $1/.072$ to the log derivative. Thus $\ell$ is a function of derivative bounded by $1700L$ plus at most $15L$ terms $\log|t-\gamma+i d|$, with real $\gamma,d$.

Each of these terms has squared $L^2(\mathbb R)$ difference under translation by $h$ at most $20h$. Indeed adding $d^2$ inside the squared modulus decreases the absolute log difference, and scaling reduces the assertion to
$$
 2\int_0^\infty\log^2(1+1/x)\,dx+
 \int_0^1\log^2((1-x)/x)\,dx<20.
$$
Split the first integral at one and use $\log(2/x)$ below one and $1/x$ above it. For the second use $\log^2 x+\log^2(1-x)$ as majorant.

Clipping cannot increase absolute differences. The Lipschitz bounds for $\psi,U$ are one, and $\|\max(-M,\ell)-U\|_{L^2[k,k+1]}\le81L$. Hence
$$
 \|H(\cdot+h)-H\|_{L^2[k,k+1]}\le1800L h+70L\sqrt h .
$$
For $h<e^{-4M}$ use instead $e^{2M}h$, from $|dF/dt|\le4(1+|t|)$ in Prediction §6 and the lower clip $e^{-M}$. Integrating the squared bounds against $dh/h^2$ up to $1/4$ costs at most
$$
 1+1620000 L^2+39200 M L^2
$$
per unit interval. Since $M\ge2304$, including the long increments gives $J(H)\le41000(T+1)ML^2$. In particular $\mathcal E(V)\le33000 T M L^2$.

Combine (4)–(6) with Prediction (5) and $\det G_N=\Delta_N/f_0^{2N}$. The energy term divided by $N$ is at most $6600 b^{5/2}/\sqrt N$, and $1500L/T\le7500 b^{5/2}/\sqrt N$. The remaining terms fit within (3). Monotonicity of $A_N$ proves its stated bound.

## 4. Error for the complete sequence

For $b=\log N\ge24$ the same finite matrices satisfy
$$
 \sum_{j\ge1}|x_{j,N}-\eta_j|\le42000\,\frac{b^{5/2}}{\sqrt N}. \tag{7}
$$
In fact let $K=\lfloor\sqrt N/(2b)\rfloor$ and let $r$ be the number of right sites with $|\Im w|<K$, counted with multiplicity. Prediction §5 gives $r\le30 K L_K\le8\sqrt N$ since $L_K\le b/2$. Removing the largest $r$ displacements leaves no more mass than removing these $r$ sites. By $\log|q(w)|\le10/|\Im w|^2$ and the same summation as in (6),
$$
 \sum_{j>r}\eta_j\le 300\sum_{k\ge K} L_k/k^2
 \le900 L_K/K\le1800 b^2/\sqrt N.
$$
From (1), the sum of $(x_{j,N}-\eta_j)_+$ through $r$ is at most $r\epsilon_N\le104 b^2/\sqrt N$. Beyond $r$ it is at most $\sum_{j>r}x_{j,N}$, which by (1) and (3) is at most $\sum_{j>r}\eta_j+20000 b^{5/2}/\sqrt N$. These arguments include $r=0$ by empty sums. Since the total $x$ mass dominates the total $\eta$ mass, twice the positive part suffices for (7).

## 5. A threshold that necessarily counts line zeros

For every fixed $r\ge1$ there is $c_r>0$ such that
$$
 \lambda_r(G_N)\ge c_r N\quad\text{for all sufficiently large }N. \tag{8}
$$
In particular, if $e^{2Nh_N}=o(N)$ then $B_N(h_N)\to\infty$ **unconditionally**, even in the case where every zero lies on the line. The proof distinguishes ordinary boundary zeros from the exponentially growing singular directions in §1.

If there are infinitely many right zeros, (8) follows from (1). Otherwise the functional equation and the unbounded zero count in Prediction §7 give infinitely many distinct line zeros. More generally, suppose $F$ has $r$ distinct circle zeros $\omega$ away from $1$ of multiplicity at least $m\ge1$. We show $\lambda_r(G_N)\gg N^{2m-1}$, with the implied constant allowed to depend on this fixed selection.

Choose a smooth function $h$ supported in $(0,2)$ equal to one near $1$. Write
$$
 p^+_{\omega,N}(z)=\sum_{j\ge0} h(j/N)(z/\omega)^j,\qquad
 p_{\omega,N}=P_N p^+_{\omega,N}.
$$
For each positive integer $d$, repeated finite differences give $|p^+_{\omega,N}(z)|\ll_d N(1+N|z-\omega|)^{-d}$ on the circle. Indeed multiplication by $(1-z/\omega)^d$ leaves $O(N)$ coefficients of size $O_d(N^{-d})$. Near $\omega$ we have $|F(z)|\ll |z-\omega|^m$. Away from it use $F\in H^2$. Integrating with $d=m+1$ gives
$$
 \|L_N(F)p_{\omega,N}\|_2=\|P_N(F p^+_{\omega,N})\|_2\ll N^{1/2-m}.
$$

On a closed circle arc of positive length avoiding $1$, the selected zeros and all other zeros, we have uniformly
$$
 z^{-N}\omega^N p_{\omega,N}(z)=-\frac1{1-z/\omega}+O(N^{-1}).
$$
Indeed multiplying the section by $1-z/\omega$ leaves the terminal term $-(z/\omega)^N$ plus the sum of first differences of $h(j/N)$. One further difference bounds this last sum by $O(N^{-1})$ there, since $h$ is flat near both endpoints of the section. The $r$ limiting rational functions are independent by their distinct poles, and $|F|$ is bounded below on this arc. Thus for any coefficients $b_\omega$ and all sufficiently large $N$,
$$
 \left\|F\sum_\omega b_\omega \omega^N p_{\omega,N}\right\|_2\gg \|b\|_2,
 \qquad
 \left\|L_N(F)\sum_\omega b_\omega \omega^N p_{\omega,N}\right\|_2
 \ll N^{1/2-m}\|b\|_2.
$$
Apply the min-max principle to $J_N$ on the resulting $r$-dimensional input space. This proves the claimed bound, hence (8) with $m=1$. At the stated threshold each of the first $r$ summands of $B_N(h_N)$ tends to one by (8), and $r$ was arbitrary.

The estimates locate the limiting excess and its individual spectral contributions. They give no independent proof that the excess vanishes. Such a proof via the triangular interpolation would have to bound the unregularized largest singular value of $J_N$ by $e^{o(N)}$ along an unbounded sequence.
