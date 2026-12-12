# The first singular aperture forces a unique extension and a new singularity

This is a necessary consequence of a hypothetical first loss of local Weil positivity. Its conclusion concerns the positive extension of the **restricted** explicit formula. The original explicit formula on the whole line has no such endpoint singularity. Identifying the two beyond the open interval would require an additional argument.

## 1. Statement

Use the local form of *One pole evaluation before the first loss of local Weil positivity*, with support centered on $I=[-R/2,R/2]$. Suppose it is nonnegative with a nontrivial null space at a finite $R>0$. Write
$$
 F(z)=\int_I f(x)e^{izx}dx,\quad
 S_l(v)=\int_{-l/2}^{l/2} e^{ivx}dx,\quad
 x_n=\log n,\quad c_n=\Lambda(n)/\sqrt n.
$$
Only $2\le n<e^R$ are included in the sums with $c_n$ below. An atom exactly at $R$ has no overlap with the interval except on a null set. The form $Q$ is linear in its first argument. Write $\mathcal W$ for the explicit formula distribution giving $Q(f,g)=\mathcal W(f*\tilde g)$ with $\tilde g(x)=\overline{g(-x)}$.

There is a unique positive measure $\mu$ of polynomial growth such that
$$
 \mathcal W_\mu(\varphi)=\int_{\mathbb R}\left(\int_{\mathbb R}
      \varphi(x)e^{itx}dx\right)d\mu(t)
$$
agrees with $\mathcal W$ on $(-R,R)$. Its support consists of all the zeros $\lambda$ of a single entire null transform $U$, all real and simple. With $q_\lambda=\mu(\{\lambda\})$,
$$
 Q(f,f)=\sum_\lambda q_\lambda |F(\lambda)|^2.
 \tag{1}
$$
Every null transform is a polynomial multiple of $U$. For consecutive positive nodes $\lambda<\lambda'$ tending to infinity and $L_\lambda=\log(\lambda/(2\pi))$,
$$
 \begin{aligned}
 q_\lambda&=\frac{L_\lambda}R-\frac2{R^2}\sum_n c_n(R-x_n)\cos(\lambda x_n)+o(1),\\
 \lambda'-\lambda&=\frac{2\pi}R+\frac4{R L_\lambda}
       \sum_n c_n\cos\big((\lambda+\lambda')x_n/2\big)\sin(\pi x_n/R)
        +o(1/L_\lambda).
 \end{aligned}                                                    \tag{2}
$$

The main obstruction holds for **every** $\chi\in C_c^\infty((0,2R))$:
$$
 \boxed{\displaystyle
 \lim_{T\to\infty}
 \frac{|(\mathcal W_\mu-\mathcal W)(\chi(x)e^{-iTx})|}{\log T}=|\chi(R)|.}
 \tag{3}
$$
In particular no positive spectral extension has a time distribution that is even a locally finite signed measure across $+R$. This includes the case in which $R$ itself is a prime-power logarithm. A single atom has bounded Fourier amplitude, whereas the mandatory discrepancy has logarithmic amplitude.

## 2. A primitive null transform

Work in the form domain $\mathcal D$, identified with its entire transforms. Its squared norm is the Fourier integral weighted by $\log(2+|t|)$ with measure $dt/(2\pi)$. As in the endpoint argument, the operator $A$ of the form has compact resolvent, the null space $\mathcal N$ is finite dimensional and the inclusion $\mathcal D\to L^2(I)$ is compact. On $\mathcal D/\mathcal N$ the form norm is equivalent to the $\mathcal D$ norm of the representative orthogonal to $\mathcal N$ in $L^2$. Indeed the first positive eigenvalue gives an $L^2$ bound there and the form plus a fixed multiple of the squared $L^2$ norm is equivalent to the squared $\mathcal D$ norm.

Write $t$ also for multiplication by the transform variable. Whenever $V,tV,W,tW$ belong to $\mathcal D$, the explicit formula gives
$$
 Q(tV,W)=Q(V,tW).
$$
This holds for the pole terms too, since the two evaluation points are conjugate. If $F(z)=0$, then $F(t)/(t-z)$ and its product by $t$ are in $\mathcal D$. In physical space solve $(i\partial_x-z)v=f$ with zero value at the left endpoint. The moment condition gives zero value at the other end. The solution belongs to $H^1$ after extension by zero and its derivative is in the form domain.

If $F=(t-z)V$ is null with $z$ nonreal, then $(t-\bar z)V$ has identical quadratic value by the multiplication symmetry. Their difference makes $V$ null. If $F=(t-\lambda)^2V$ is null at a real double zero, then
$Q((t-\lambda)V,(t-\lambda)V)=Q(F,V)=0$.
Divide whenever the resulting function is null. The procedure stops since any successive chain of such quotients is linearly independent, as one sees by dividing by the last quotient and comparing polynomial degrees. The resulting nonzero null transform $U$ thus has only simple real roots, and
$$
 U_\lambda(t)=U(t)/(t-\lambda),\qquad Q(U_\lambda,U_\lambda)>0
$$
at each of them. For every $F\in\mathcal D$ subtract $F(\lambda)U_\lambda/U'(\lambda)$ to create a zero at $\lambda$. Division and multiplication symmetry show
$$
 Q(F,U_\lambda)=\frac{F(\lambda)}{U'(\lambda)}Q(U_\lambda,U_\lambda).
 \tag{4}
$$
In particular every null transform vanishes at those sites and the $U_\lambda$ are mutually orthogonal.

## 3. Completeness at the singular endpoint

For $U(z)\ne0$ put
$$
 C_zF(t)=\frac{F(t)-F(z)U(t)/U(z)}{t-z}.
$$
For fixed $z$ this is bounded from $L^2(I)$ into the transforms of $H^1$ functions extended by zero, by the differential equation above and bounded point evaluation. It varies continuously with $z$ there away from the roots, by the explicit integral solution. For nonreal $z$ it sends $\mathcal N$ into itself by the division result. Continuity gives the same at real regular points. On the quotient this is a compact operator by the compact inclusion into $L^2(I)$. Multiplication symmetry and the nullity of $U$ give
$$
 C_z^*=C_{\bar z},\qquad C_z-C_w=(z-w)C_z C_w .
$$
For the adjoint, pair $(t-z)C_z F$ with $C_{\bar z}G$ and move the multiplier. The second identity follows by substitution. In particular $C_i$ is normal. It has trivial kernel on the quotient. Indeed if $C_iF$ is null, then $(t-i)C_iF$ pairs to zero with every smooth compactly supported test by multiplication symmetry, hence with the domain by density. This makes $F$ null as well.

Every nonzero eigenvalue $b$ of $C_i$ is of the form $(\lambda-i)^{-1}$ for real $\lambda$, since $b-\bar b=2i|b|^2$. The resolvent identity precludes $U(\lambda)\ne0$ by applying it with $w=\lambda$ to the eigenvector. The corresponding eigenspace is one-dimensional. If $F(\lambda)=0$, write $F=(t-\lambda)V$. Then
$$
 C_i F=V+(i-\lambda)C_iV,
$$
whose projection to the $b$-eigenspace is zero. Hence the projection of $F$ to that eigenspace is zero. Since $C_i U_\lambda=(\lambda-i)^{-1}U_\lambda$, the assertion follows. The compact normal spectral theorem and (4) now give (1) with
$$
 q_\lambda=Q(U_\lambda,U_\lambda)/|U'(\lambda)|^2.
$$
Finally the finite-dimensional space of entire quotients $F/U$ for $F\in\mathcal N$ is invariant under $p(t)\mapsto(p(t)-p(i))/(t-i)$. This map has no nonzero eigenvalue on entire functions, as its eigenvector equation immediately shows. It is nilpotent on the finite-dimensional space, so the quotients are polynomials.

Testing (1) on translates in frequency of one smooth bump with transform bounded below near zero gives $\mu([t-1,t+1])\ll_R\log(2+|t|)$, using finitely many translates to cover a unit band. Thus $\mathcal W_\mu$ is a distribution. The equality for convolutions of smooth tests inside $I$ implies equality on $(-R,R)$ by a partition of unity and approximation of one of the two inputs by an interior point mass. In fact every point in that interval is a difference of two interior points, so this approximation works on a neighborhood of each point. For any other positive measure giving the same distribution there, equality of norms extends from the smooth core to the form domain. To see the identification, a core approximation converges in the measure's $L^2$ and pointwise on the real axis by physical $L^2$ convergence on $I$. Its measure limit must therefore be the asserted transform. Testing $U$ forces support on its roots and testing $U_\lambda$ fixes each weight. This proves uniqueness.

## 4. The prime-power terms at high nodes

Let $P$ denote the orthogonal projection in $L^2(I)$ onto the null space and $A^\dagger$ the inverse on its orthogonal complement, extended by zero on the kernel. This is compact. Put $e_t(x)=e^{-itx}\mathbf1_I(x)$ and $L_t=\log(t/(2\pi))$ for large positive $t$. These vectors are in the operator domain. With $\tau_y f(x)=f(x-y)$ and all translations restricted back to $I$, the explicit formula gives
$$
 r_t=(A-L_t)e_t=-\sum_n c_n(\tau_{x_n}+\tau_{-x_n})e_t+o_{L^2}(1).
 \tag{5}
$$
Indeed the Fourier transform is $S_R(\xi-t)$ and $D(\xi)=\Re\psi(1/4+i\xi/2)-\log\pi$. The $L^2$ norm of $(D(\xi)-L_t)S_R(\xi-t)$ tends to zero. On $|\xi-t|\le t/2$ bound the difference of multipliers by $C(1+|\xi-t|)/t$ by Stirling. On the rest use $|S_R(\xi-t)|\le2/|\xi-t|$ and the logarithmic growth of $D$, which gives squared integral $O_R(\log^2(t)/t)$. The two pole terms are a finite-rank operator and vanish in norm on the weakly null sequence $e_t$. In particular $r_t$ is bounded and weakly null. Hence $A^\dagger r_t=o_{L^2}(1)$ and $Pe_t=-Pr_t/L_t=o_{L^2}(1/L_t)$.

For $s-t$ bounded, apply $A^\dagger e_t=(e_t-Pe_t-A^\dagger r_t)/L_t$ twice, moving the second inverse by self-adjointness. This gives
$$
 \begin{aligned}
 \langle A^\dagger e_t,e_s\rangle
 &=\frac{S_R(s-t)}{L_t}-\frac{\langle r_t,e_s\rangle}{L_t L_s}+o(L_t^{-2}),\\
 \langle r_t,e_s\rangle
 &=-2\sum_n c_n\cos((s+t)x_n/2)S_{R-x_n}(s-t)+o(1).
 \end{aligned}                                                      \tag{6}
$$
The second equality follows from the lengths and centers of the overlapping intervals. At nodes $t,s$, (4) shows that the left side in the first line is $1/q_t$ for $s=t$ and zero otherwise. The diagonal proves the first line of (2). The off-diagonal shows that every bounded difference of distinct high nodes must tend in distance to
$\{2\pi j/R:j\in\mathbb Z,\ j\ne0\}$.

## 5. No missing nodes and the endpoint obstruction

For $T\to+\infty$ translate the measure by $-T$ and divide by $L_T$, obtaining $\eta_T(E)=\mu(T+E)/L_T$. The unit-band bound permits extraction of a vaguely convergent subsequence from every sequence and passage against Schwartz functions, since the normalized unit masses at offset $y$ are $O_R(1+\log(2+|y|))$. Every limit $\eta$ satisfies
$$
 \mathcal W_\eta=\delta_0\qquad\text{on }(-R,R).
$$
Indeed on that interval test $\mathcal W$ against $e^{-iTx}\varphi(x)/L_T$. The finite-measure terms vanish in the limit. In the multiplier integral $D(T+v)/L_T\to1$ and the transformed test decreases rapidly, so the limit is $\varphi(0)$.

In particular the limit is nonempty. By (6), distinct nodes in any bounded offset range are uniformly separated at large height and all limiting differences are multiples of $2\pi/R$. Thus the limit is supported on one translate $\alpha+(2\pi/R)\mathbb Z$. Its time distribution is quasi-periodic, with $\mathcal W_\eta(x+R)=e^{i\alpha R}\mathcal W_\eta(x)$. The restriction to $(-R,R)$ then forces
$$
 \mathcal W_\eta=\sum_{j\in\mathbb Z} e^{ij\alpha R}\delta_{jR},
 \qquad \eta=\frac1R\sum_{j\in\mathbb Z}\delta_{\alpha+2\pi j/R}
$$
by Fourier uniqueness or the Fourier series of a periodic point mass. Every consecutive high gap must therefore tend to $2\pi/R$. Otherwise translate by the left node of an offending gap and take a subsequential limit. The limit has an atom at zero by (2)'s diagonal estimate, and the next atom must be $2\pi/R$ with no intervening one. Uniform separation and the diagonal weights exclude extra nodes vanishing in the limit.

Now take consecutive nodes in (6). The derivative of $S_R$ at $d=2\pi/R$ is $-R/d$, while $S_{R-x_n}(d)=2\sin(\pi x_n/R)/d$. The first-order expansion gives the second line of (2). Finally, for a test supported in $(0,2R)$, every subsequential limit as above gives the same modulus $|\chi(R)|$ for the normalized translated transform. The actual explicit formula is a locally finite signed measure on this interval, a smooth density plus finitely many prime-power point masses on compact subsets. Its normalized contribution vanishes. This proves (3).

## 6. What remains

A positive extension that is a measure in a neighborhood of the endpoint would exclude this first loss, even without any agreement beyond the endpoint. The explicit distribution itself has that regularity. Only its restriction to the open interval is known to have a positive extension in the hypothetical situation considered here. Equality of distributions on that open interval permits a new singularity at its boundary. Equation (3) makes the severity of the needed continuation precise. The pole and the exact prime jumps in (2) do not by themselves establish the missing regularity of a positive extension.

## 7. A single remote prime suffices to force a singular aperture

This section assumes neither global nonnegativity of the original explicit formula nor the endpoint hypothesis of §1. The input for the exact form is the unconditional compact explicit formula. With $z_\rho=(\rho-1/2)/i$ it gives
$$
 Q(f,f)=\sum_\rho F(z_\rho)\overline{F(\bar z_\rho)}
$$
for smooth compactly supported $f$, counting multiplicities. This is a paired sum even if some $z_\rho$ are nonreal. The Fourier transform of $\Phi$ at $z$ equals $\xi(1/2+iz)$, which vanishes at both arguments of each summand by the functional equation and conjugation.

There is a direct check on any proposed automatic continuation. Keep the gamma and pole terms exactly. For **any** prime $p$, increase its Euler multiplicity from 1 to 2, subtracting from $\mathcal W$ the positive measure
$$
 \nu_p=\sum_{j\ge1}\frac{\log p}{p^{j/2}}
     (\delta_{j\log p}+\delta_{-j\log p}).
$$
The new distribution necessarily has a negative compact test, independently of RH. Its perturbation has operator norm on every aperture at most the total variation $2\log p/(\sqrt p-1)$, tending to zero. All apertures through $\log p$ are unchanged. The new distribution lacks the required global compatibility with the standard zeta functional equation.

Indeed, take the strictly positive centered Jacobi kernel $\Phi$ with bilateral transform $\xi(1/2+z)$ and let $f_l=\Phi\,\omega(x/l)$ with a nonnegative smooth compact cutoff $\omega$ equal to one on $[-1,1]$. Then $Q(f_l,f_l)\to0$. In the compact explicit formula each site evaluation tends to zero by the transform identity and symmetry of the zeros. Two integrations by parts give a uniform bound $C/(1+|z|^2)$ for the transforms on $|\Im z|\le1/2$, by the double-exponential tails of the differentiated kernel. The zero count permits dominated convergence. But $(f_l*\tilde f_l)(\log p)\to(\Phi*\Phi)(\log p)>0$ for fixed $p$. All other contributions from the subtracted measure have the same weak sign. Thus the modified value is negative eventually.

In fact for large $p$ there is already a negative test of aperture
$$
 \log p+O((\log p)/p).
$$
For details set $a=(\log p)/2$, $h=C\log p/p$ and use a smooth cutoff $0\le\eta\le1$ equal to one on $|x|\le a+h$ and zero on $|x|\ge a+2h$, with derivatives of orders $j=1,2$ bounded by $O(h^{-j})$. Write $f=\eta\Phi$ for the truncated kernel. For each fixed $j\le2$, the differentiated Jacobi series gives
$$
 |\Phi^{(j)}(x)|\ll e^{(9/2+2j)|x|}\exp(-\pi e^{2|x|}).
$$
The $L^1$ norms of the first two derivatives and the value of $f-\Phi$, all with the weight $e^{|x|/2}$, are at most $O(p^{10}e^{-\pi p e^{2h}})$. Indeed for $j=0,1,2$ expand
$$
 (f-\Phi)^{(j)}=\sum_{k=0}^j {j\choose k}(\eta-1)^{(k)}\Phi^{(j-k)}.
$$
Every term is supported on $|x|\ge a+h$ and its cutoff factor is $O(p^k)$ because $h^{-1}\le p$ for large $p$. Substitution of $v=e^{2|x|}$ bounds the weighted integral by a constant times
$$
 p^k\int_{p e^{2h}}^\infty v^{3/2+j-k}e^{-\pi v}dv
 \ll p^{3/2+j} e^{-\pi p e^{2h}},
$$
which is more than sufficient. Since the full kernel vanishes on the sites in the transform variable, two integrations by parts and the compact explicit formula bound $|Q(f,f)|$ by $O(p^{20}e^{-2\pi p e^{2h}})$. On the other hand, integrating the autocorrelation at $2a$ over $|x-a|\le1/p$ and using the first positive Jacobi term gives
$$
 (f*\tilde f)(2a)\gg p^{7/2} e^{-2\pi p}.
$$
Both factors there equal their uncut values and the sum of the two exponential arguments is $2\pi p\cosh(2(x-a))=2\pi p+O(1/p)$. The ratio of the absolute original value to the contribution from the first pair of added atoms is $O(p^{17}e^{-2\pi p(e^{2h}-1)}/\log p)$, at most $O(p^{17-4\pi C}/\log p)$. Thus $C=10$ suffices. The compactness and aperture continuity argument for the original form applies unchanged, so there is a first singular aperture. If the original form is strictly positive through $\log p$, this endpoint lies strictly above $\log p$ and at most $\log p+4h$.

Every structural conclusion in §§1–5 applies to this modified aperture with the modified weights. Thus preserving the smooth terms, the signs, the prime-power pattern and every other prime, with an arbitrarily small perturbation in operator norm, still permits the singularity. Identifying the exact global property that excludes it for the original coefficients remains the issue.

### Uniqueness under signed finite-measure changes

The single-prime conclusion has a qualitative extension that also covers **removing** atoms and making signed changes. If $\nu$ is any real even finite measure on the line vanishing in a neighborhood of zero and $\mathcal W+\nu$ gives a globally nonnegative form, then $\nu=0$.

Here the only global nonnegativity hypothesis is on the modified form. Test it on $f_l*g$ for arbitrary smooth compactly supported $g$, with the first cutoffs of §7. The contribution from $\mathcal W$ tends to zero by the same spectral argument, since the transform of $g$ is bounded on $|\Im z|\le1/2$. Also $f_l*g\to\Phi*g$ in $L^2$ by Young's inequality. The quadratic form of $\nu$ is continuous there. Fourier transformation therefore gives
$$
 \int_{\mathbb R}\widehat\nu(t)\,|\xi(1/2+it)|^2\,|G(t)|^2dt\ge0 ,
$$
where $G$ is the transform of $g$. The multiplier is bounded continuous. Modulate and dilate a fixed nonzero bump so its normalized squared transform approaches a point mass at any prescribed frequency. This proves nonnegativity of the multiplier everywhere, hence $\widehat\nu\ge0$ by continuity and the discreteness of the real zeros of $\xi(1/2+it)$. Now take a nonzero test so short that its autocorrelation lies inside the gap of $\nu$. The integral of $\widehat\nu$ times its squared transform is zero. Since that transform has isolated real zeros, $\widehat\nu$ vanishes everywhere. Fourier uniqueness proves the assertion. This argument identifies the only possible globally positive member of this family, without proving existence.
## 8. A spectral upper bound from the Jacobi kernel

Assume $R\ge4$ and let $\mu$ be **any** positive measure whose time distribution agrees with the original $\mathcal W$ on $(-R,R)$. This includes the hypothetical measure of §1. Put
$$
 X=e^R,\qquad E_X=X^{7/2}e^{-\pi X},\qquad
 \Xi(t)=\xi(1/2+it)=\int_{\mathbb R}\Phi(x)e^{itx}dx .
$$
Then
$$
 \boxed{\quad \|\Xi\|_{L^2(\mu)}\ll E_X.\quad}                 \tag{7}
$$
In addition, at **every** nonreal zero $z$ of $\Xi$ of multiplicity $m$,
$$
 \boxed{\quad \sqrt m\,|\Im z|^m\,\frac{|\Xi^{(m)}(z)|}{m!}\ll E_X.\quad} \tag{8}
$$
The constants here and below are independent of $R,\mu$, the height, the multiplicity and all zero spacings. In particular (7) bounds $\sum_\lambda q_\lambda|\Xi(\lambda)|^2$ by $O(X^7 e^{-2\pi X})$ at a first singular aperture. The cancellation used here is that $\Xi$ vanishes at the exact sites of the original explicit formula.

### Uniform sampling and truncation

Fix once and for all a real, even, nonnegative smooth function $g$ of integral one supported in $(-1/100,1/100)$. For real $T$ put $g_T(x)=e^{-iTx}g(x)$ and $G_T(t)=\widehat g(t-T)$, with the positive exponential convention of §1. Thus $|G_T(z)-1|\le e^{2/100}-1$ for $|z-T|\le2$. On $|\Im z|\le1$ one has $|G_T(z)|\ll(1+|\Re z-T|)^{-2}$ by integration by parts. Write
$$
 \|F\|_{\mathcal Z}^2=\sum_\rho |F(z_\rho)|^2
$$
counting multiplicities. The Riemann–von Mangoldt unit interval count gives $\|G_T\|_{\mathcal Z}^2\ll\log(2+|T|)$. Pairing the compact test $g_T$ with itself, then using Cauchy–Schwarz and conjugation symmetry of the sites, gives
$$
 \mu([T-1,T+1])\ll\|G_T\|_{L^2(\mu)}^2
 =Q(g_T,g_T)\le\|G_T\|_{\mathcal Z}^2\ll\log(2+|T|).
$$
The fixed support of $g$ makes this bound uniform in $R$.

Suppose a smooth function $v$ and its first two derivatives satisfy the bounds of §7 for $\Phi$ on $|x|\ge1$, with the same uniformity of constants. Take $a=R/2$ and a smooth cutoff $\eta_R$ equal to one on $|x|\le a-2/X$ and zero on $|x|\ge a-1/X$, with $|\eta_R^{(k)}|\ll X^k$ for $0\le k\le2$. For $0\le j\le2$ Leibniz's rule and $u=e^{2|x|}$ give
$$
 \int e^{|x|/2}|((1-\eta_R)v)^{(j)}(x)|\,dx
 \ll\sum_{k=0}^j X^k\int_{Xe^{-4/X}}^\infty
             u^{3/2+j-k}e^{-\pi u}du\ll E_X ,
$$
since $Xe^{-4/X}\ge X-4$. Write $F=\widehat v$ and $F_R=\widehat{\eta_R v}$. Two integrations by parts give
$$
 |F(t)-F_R(t)|\ll E_X/(1+|t|^2)\qquad(|\Im t|\le1/2).
$$
Summing by unit intervals now yields
$$
 \|F-F_R\|_{L^2(\mu)}+\|F-F_R\|_{\mathcal Z}\ll E_X.       \tag{9}
$$
Only the tails of $v$ are required to be uniform. For $v=\Phi$, the uncut samples vanish. The compact formula and the extension identity imply
$$
 \|F_R\|_{L^2(\mu)}^2
 =\sum_\rho F_R(z_\rho)\overline{F_R(\bar z_\rho)}
 \le\|F_R\|_{\mathcal Z}^2\ll E_X^2 ,
$$
which proves (7) by (9).

### Division with no loss in the height

If $\widehat h(w)=0$ and $|\Im w|\le1$, division by $t-w$ in the transform variable is realized by
$$
 (D_w h)(x)=i\int_0^\infty e^{iwy}h(x+y)\,dy
           =-i\int_0^\infty e^{-iwy}h(x-y)\,dy .
$$
Here $h$ is smooth with double-exponential tails. The equality follows from the vanishing moment, and $(i\partial_x-w)D_wh=h$. For $1\le k$ successive divisions allowed by a zero of order at least $k$, the first formula iterates with kernel $i^k e^{iwy}y^{k-1}/(k-1)!$ on $y\ge0$, with the corresponding leftward formula on the other side. For $|x|\ge1$ integrate away from zero and differentiate $h$ inside the integral. The bound of §7 for $h^{(j)}$ at $x$ acquires at most the factor
$$
 \int_0^\infty\frac{y^{k-1}}{(k-1)!}
  e^{-(2\pi e^{2|x|}-9/2-2j-1)y}\,dy
 =(2\pi e^{2|x|}-9/2-2j-1)^{-k}\le1
$$
by $e^{2y}\ge1+2y$. Thus (9) holds uniformly for $F_z(t)=\Xi(t)/(t-z)^m$ at any zero $z$ of multiplicity $m$.

For a nonreal such $z$ put $d=|\Im z|$ and $Y=\sqrt m\,|\Xi^{(m)}(z)|/m!$. The sole nonzero site of $F_z$ is $z$, so $\|F_z\|_{\mathcal Z}=Y$, and likewise for $F_{\bar z}$. Their uncut paired sum has modulus $Y^2$. Replacing them by their compact truncations changes that sum by $O(E_X Y+E_X^2)$ by (9). On the real line $|F_z|,|F_{\bar z}|\le d^{-m}|\Xi|$. Thus the compact paired sum, which is an $L^2(\mu)$ inner product, has modulus $O(d^{-2m}E_X^2)$ by (7) and (9). Absorbing the linear error proves (8).


## 9. A bound for the displacements without zero separation

We give a different construction. It works directly with the compact Weil formula, without a positive extension, a bound on a zeta derivative, or an arithmetic upper. The following implication is **local**. Write $X=e^R$, $b=4\pi X e^{-1/X}$, $K=2\lceil(\log b)^2\rceil$ and
$$
 G_b(t)=\begin{cases}
 \tfrac12\left(\sqrt{b^2-t^2}-|t|\arccos(|t|/b)\right)& |t|\le b,\\
 0& |t|>b .
 \end{cases}
$$
In this section $R$ is sufficiently large. Suppose $Q$ is nonnegative on smooth tests supported in $(-R/2,R/2)$. Every site $z_\rho=T+i d$ of the actual explicit formula with $0<d\le 1/2$ and $0\le T\le b-2$ then satisfies
$$
 \boxed{G_b(T)\ \le C\big(\log^2 b+\log(2+T)\log(2/d)\big)}.    \tag{10}
$$
The constant is absolute. By symmetry this applies to either sign of the displacement and height. In particular for every fixed $0<\epsilon<4\pi$,
$$
 |\Re\rho-1/2|\le\exp\!\left(-c_\epsilon\,\frac{X}{\log(2+|\Im\rho|)}\right)
 \qquad (|\Im\rho|\le (4\pi-\epsilon)X).                          \tag{11}
$$
Indeed $G_b(t)=\frac12\int_{|t|}^b\arccos(u/b)\,du$ on the interior, which is $\gg_\epsilon X$ in this range. Zeros on the line satisfy (11) trivially.

Also, **unconditionally**, the bottom of the form on $L^2$ of this interval satisfies
$$
 \lambda_R\le \exp\big(-4\pi e^R+O(R^2)\big).                     \tag{12}
$$
This is an upper bound, including the possibility of a negative eigenvalue. No matching lower bound or optimality of the constants is asserted.

### 9.1 A continuous logarithmic potential

Use the following signed density on the positive axis, independent of prime values.
$$
 \lambda(t)=\frac1{2\pi}\left(\log(t/(2\pi))
        -{\bf1}_{t>b}\operatorname{arcosh}(t/b)\right).
$$
The second term is defined to be zero for $t\le b$. The small negative portion near zero occurs only in the comparison integral. At infinity the density tends to $a=\log(b/(4\pi))/(2\pi)$ and $\lambda(t)-a=O(b^2/t^2)$ for $t\ge2b$. We claim
$$
 \int_0^\infty \log|1-x^2/t^2|\,\lambda(t)\,dt=G_b(x)-b/2
 \qquad (x\in\mathbb R).                                           \tag{13}
$$

To see this take the analytic logarithm in the upper half-plane real on the positive imaginary axis. The complex integral with this logarithm has derivative
$$
 \int_0^\infty\frac{2z\lambda(t)}{z^2-t^2}\,dt
   =-\frac i2\big(\log(z/(2\pi))-\operatorname{arcosh}(z/b)\big),
 \qquad \Im z>0.                                                  \tag{14}
$$
The branch of arcosh is positive just above $z>b$ and equals $i\arccos(x/b)$ just above $0<x<b$. At $z=iy$, $y>0$, the Poisson average of $\log(t/(2\pi))$ on the positive half-axis is $\log(y/(2\pi))$ by scaling and inversion. The corresponding normalized average of the subtracted term is
$$
 \frac2\pi\int_b^\infty\frac{y\operatorname{arcosh}(t/b)}{y^2+t^2}dt
 =\frac2\pi\int_b^\infty\frac{\arctan(y/t)}{\sqrt{t^2-b^2}}dt
 =\operatorname{arsinh}(y/b).
$$
Integrate by parts for the first equality and differentiate in $y$, substituting $v=\sqrt{t^2-b^2}$, for the second. This proves (14) on the imaginary axis and hence everywhere above the real axis. The real part of the logarithmic integral tends continuously to its boundary values. Locally this follows by uniform integrability of the logarithmic singularities, also against $1+|\log t|$ near zero by Cauchy–Schwarz. The tail has a locally uniform $O_b(t^{-2})$ bound. Taking real parts of (14) on positive intervals gives derivative $-\arccos(x/b)/2$ for $0<x<b$ and zero beyond $b$. The value at zero is zero. Evenness gives (13).

### 9.2 A product of the required exponential type

Take all positive-height sites $u=z_\rho$ with $0<\Re u\le b$, with multiplicity. For the remaining factors take real points $v_j>b$ determined by $\int_b^{v_j}\lambda(t)dt=j$, for $j=1,2,\ldots$. The latter density is positive. Write
$$
 P(z)=\prod_u (1-z^2/u^2),
$$
including both lists in the product. This is a real even entire function. Let $N(t)$ count the positive projections $\Re u\le t$. By the Riemann–von Mangoldt formula up to $b$ and rounding thereafter,
$$
 \left|N(t)-\int_0^t\lambda(v)dv\right|\ll\log b
 \quad(t\ge1).
 \tag{15}
$$
In any positive unit interval meeting $[0,b+2]$ the number of projections is $O(\log(2+t))$ at location $t$, and beyond this range it is $O(\log b)$. There are no sites near zero, for example by [Sphere §2](../local/proofs/Sphere.md).

For fixed $b$, $\#\{|u|\le t\}=at+O_b(1)$ as $t\to\infty$. This proves normal convergence of the product and exponential type at most $\pi a=(R-1/X)/2$. Indeed at radius $r$ its log modulus is bounded above by the sum of $\log(1+r^2/|u|^2)$, equal to $\pi a r+O_b(\log(2+r))$ by partial summation, integrating the bounded discrepancy from 1 to infinity.

Here are the real-axis estimates with constants uniform in $b$. For $z=x+iy$, $|y|\le1$, we have
$$
 \log|P(z)|\le G_b(x)-b/2+C\log b\log(b+|x|).
 \tag{16}
$$
For $0\le T\le b-2$, a site $z_0=T+id$ as above has a circle $\mathcal C$ centered at $z_0$ of some radius $r\in[d/4,d/2]$ on which
$$
 \log|P(w)|\ge G_b(T)-b/2-C\left(\log^2 b+\log(2+T)\log(2/d)\right).
 \tag{17}
$$

For details write $\ell(s)=\log\max(1,|s|)$. For $x\ge0$ use
$$
 H_x(t)=\ell(x-t)+\ell(x+t)-2\ell(t).
$$
The total variation on $[0,\infty)$ is $O(\log(2+x))$. Integrate the three absolute derivatives up to $2x+2$ and use $O(x^2/t^3)$ for the combined derivative beyond. Since $H_x(\infty)=0$ and the discrepancy is bounded also down to zero, (15) and integration by parts compare its discrete sum with its integral at cost $O(\log b\log(2+x))$. Restoring the logarithms in the integral costs $O(\log b)$ since only intervals of length two at the singularities are involved. Near zero use the integrability of products of two logarithms uniformly under bounded shifts. In the discrete sum replacing $-2\ell(\Re u)$ by $-2\log|u|$ costs $O(\log b)$ by inverse squares. For either numerator term at horizontal distance at least one, the vertical displacement changes each log by at most a constant times the inverse squared horizontal distance. The total is $O(\log b)$. At distance below one the log is bounded above by an absolute constant. This proves (16), using evenness for negative $x$.

For (17) take the $m=O(\log(2+T))$ roots of $P$ with real parts within three units of $T$, including repetitions. For a radius uniformly distributed in $[d/4,d/2]$, each expectation of
$\log^+(d/|r-|u-z_0||)$
is bounded absolutely by integration of a logarithm. Choose one radius for which the sum is $O(m)$ and no root lies on the circle. The reverse triangle inequality bounds the loss in all the clipped nearby logarithms by $m\log(1/d)+O(m)$ simultaneously on the circle. Together with the preceding comparison and the bounded slope of $G_b$ this proves (17). No lower bound on spacing between distinct zeros has been used.


### 9.3 Compact tests and the small Rayleigh quotient

Use the real entire multiplier
$$
 M(z)=\left(\frac{\sin(z/(100bK))}{z/(100bK)}\right)^K .
$$
It is $1+O(1/K)$ uniformly for $|z|\le 2b$ by Taylor expansion and is of type $1/(100b)<1/(2X)$. On $|\Im z|\le1$ it is bounded by an absolute constant times $\min(1,(100bK/|\Re z|)^K)$. The two estimates follow respectively from the integral for sinc and the bound on the sine. Since $K\gg\log^2 b$, (16) implies
$$
 |M(z)P(z)|\le \frac{\exp(-b/2+C\log^2 b)}{(1+|\Re z|)^6}
 \qquad(|\Re z|\ge b,\ |\Im z|\le1).                             \tag{18}
$$
Indeed up to $100bK$ the logarithmic loss including the power six is $O(\log^2 b)$, and above $100bK$ the additional $O(\log b)\log(|\Re z|/(100bK))$ is absorbed by the sinc power.

The product $MP$ is thus square integrable on the real axis of exponential type strictly less than $R/2$. By the $L^2$ Paley–Wiener theorem its inverse transform is supported strictly inside $(-R/2,R/2)$. The explicit formula applies to this test. Convolve the inverse with a smooth compact approximate identity, keeping the support inside the interval. The transforms converge in the log-weighted norm by dominated convergence. Their site values converge in $\ell^2$ by (18) and boundedness of the approximate identity transforms on the strip. This proves the assertion and applies also to the tests with the same decay used below.

The transform $MP$ vanishes at every site with $|\Re z_\rho|\le b$. By (18) and the unit count, the modulus of its paired sum is at most $\exp(-b+C\log^2 b)$. Its value at zero is one, so the squared physical norm is at least $1/R$ by Cauchy–Schwarz. This proves (12), since $b=4\pi X+O(1)$.

### 9.4 Interpolating a cluster with no denominators from internal spacing

With $\mathcal C$ as in (17), take the sum of residues at the zeros of $P$ inside $\mathcal C$ of
$$
 \frac{P(z)}{P(w)(z-w)}
$$
in the variable $w$, for $z$ away from the roots, and call its entire continuation $A(z)$. A zero of order $m$ gives a linear combination of $P(z)/(z-u)^j$ for $1\le j\le m$, so $A$ is entire of type at most $\pi a$. For $z$ outside the circle this is the positively oriented contour integral divided by $2\pi i$. For $z$ inside, the pole at $w=z$ has residue $-1$ when $P(z)\ne0$, so $A(z)$ equals one plus the contour integral divided by $2\pi i$. By continuation, $A$ takes the value one at every inside zero and zero at all other roots of $P$. The disk stays strictly above the real axis. Its conjugate is disjoint and both stay inside $|\Re z|< b$.

Write $A^\#(z)=\overline{A(\bar z)}$ and set $F=M(A-A^\#)$. For $|\Re z|\ge b$ the contour is at distance greater than one from $z$, and the same is true of its conjugate. Using (17)–(18), the exterior integral gives, for $|\Im z|\le1$ in this range,
$$
 |F(z)|\le (1+|\Re z|)^{-6}
 \exp\!\left(-G_b(T)+C\log^2 b+C\log(2+T)\log(2/d)\right).
 \tag{19}
$$
This bound needs no estimates on individual residues. The same compactness and approximation argument as for $MP$ applies.

At the selected sites $F=M$ and at their reflections $F=-M$. Their paired summands are $-M(z_\rho)^2$ of real part at most $-1/2$ each, and there are at least two with multiplicity. Every other site up to absolute height $b$ contributes zero. Nonnegativity requires the remaining sum to have modulus at least one. Its modulus is bounded by an absolute constant times the square of the exponential in (19), by the unit count. This proves (10).

### 9.5 Improving the exponent in the interior

On every strictly smaller band, one can replace the denominator $\log(2+|\Im\rho|)$ in (11) by $R/\log R$, retaining (11) when stronger. More explicitly,
$$
 |\Re\rho-1/2|\le\exp(-c_\epsilon X\log R/R)
 \qquad (|\Im\rho|\le (4\pi-\epsilon)X).                          \tag{20}
$$

To prove this, use (11) first with $\epsilon/2$. For $0\le T\le(4\pi-\epsilon)X$ put $h=(\log R)/4$ and $S(z)=\sin(h(z-T))/(h(z-T))$. The paired explicit formula for $S$ gives
$$
 \sum_\rho S(z_\rho)^2=O(R/h).
$$
Indeed, the physical test is the modulation at $T$ of $\mathbf1_{[-h,h]}/(2h)$, of squared norm $1/(2h)$. The gamma integral costs $O(R/h)$ by the log bound for its multiplier, using $|S(t)|\le\min(1,1/(h|t-T|))$ for real $t$. The pole terms cost $O(e^h)$ and the prime translations cost at most
$h^{-1}\sum_{n\le e^{2h}}(\log n)/\sqrt n=O(e^h)$.
The identity follows by the same approximation as above, here with inverse first-power decay on the strip, which suffices for square summability.

The sites outside the larger band are at horizontal distance $\gg_\epsilon X$ and have total absolute contribution $O_\epsilon(e^h R/(h^2 X))$ by the unit count and $|\sin(h(z_\rho-T))|\le e^{h/2}$. Inside it, the replacement of $S(z_\rho)^2$ by $S(\Re z_\rho)^2$ costs $o(1)$ in total. The derivative of the square is $O(h e^h)$ in this strip by the integral representation, there are $O(XR)$ sites, and the maximum displacement is at most $\exp(-c_\epsilon X/R)$ by (11). The real samples are nonnegative and at least $(\sin 1)^2$ for $|\Re z_\rho-T|\le1/h$. Thus the number of these close sites, with multiplicity, is $O_\epsilon(R/\log R)$.

Repeat the circle argument for (17). By (11) the center displacement and radius are $o(1/h)$. For projected distances greater than $1/h$ but below three, the loss from clipping is at most $\log(2h)$ per site, hence $O(R^2)$ in all. Only $O_\epsilon(R/\log R)$ roots now require the radius averaging bound. Repeating (19) and using $G_b(T)\gg_\epsilon X$ proves (20).

All statements (10), (11) and (20) start with positivity at the indicated length. They do not prove positivity on any longer interval. In particular (12) leaves room for extremely small eigenvalues even if every site is real. Using a bound for one length as a uniform lower bound for all lengths would reverse the implication.


### 9.6 Many small directions, without assuming positivity

Let $A_R$ denote the self-adjoint operator of the original form at aperture $R$. Write $\lambda_{k,R}$ for its $k$th eigenvalue in increasing order and $s_{k,R}$ for the $k$th smallest absolute value of an eigenvalue, counting multiplicities in both lists. Thus $\lambda_{1,R}=\lambda_R$. For every integer $1\le k\le X$ put
$$
 D_k=R^2+k\log(eX/k).
$$
Uniformly for sufficiently large $R$ we have
$$
 \boxed{\quad
 \lambda_{k,R}\le\exp(-4\pi X+C D_k),\qquad
 s_{k,R}\le\exp(-2\pi X+C D_k).
 \quad}                                                          \tag{21}
$$
In fact the first upper bound holds for the **absolute value of the quadratic form** on all unit vectors of one $k$-dimensional subspace. This alone allows cancellation between positive and negative eigenspaces. The second estimate controls the distance to zero in the spectrum itself. Both bounds are unconditional.

Use the product $P_B$ of §9.2 with $b$ replaced by
$$
 B=4\pi X\exp(-(k+R^2)/X),\qquad
 L=4k+2\lceil(\log B)^2\rceil,\qquad
 M_B(z)=\left(\frac{\sin(z/(100B))}{z/(100B)}\right)^L .
$$
Here $4X\le B\le4\pi X$ for all large $R$, and $4\pi X-B\le4\pi(k+R^2)$. The type of $P_B$ is at most $R/2-(k+R^2)/(2X)$, and $L/(100B)<(k+R^2)/(2X)$. Use the space of transforms
$$
 F(z)=M_B(z)P_B(z)p(z),\qquad \deg p<k .
$$
It has dimension $k$. We use the same normalization to bound the norm from below and the tail from above.

For $0\le j<k$ choose $x_j\in[2j,2j+1]$ at horizontal distance at least $(\log B)^{-2}$ from every root of $P_B$. This is possible since the projections in the interval enlarged by one unit on each side number $O(\log B)$, so their excluded intervals have total length $O(1/\log B)$. In the clipped-logarithm comparison of §9.2, restoring each nearby logarithm now loses at most $2\log\log B$. It follows that
$$
 \log|P_B(x_j)|\ge G_B(x_j)-B/2-O(\log^2 B)\ge -C(k+R^2)
$$
by the bounded slope of $G_B$. Also $x_j/(100B)\le1/200$, so the sinc factor before raising to the power $L$ is bounded below by a positive constant. Hence $|M_B(x_j)P_B(x_j)|\ge\exp(-C(k+R^2))$.

For any nonzero member of the space normalize $\max_j|p(x_j)|=1$. Since $|x_i-x_j|\ge|i-j|$, Lagrange interpolation gives
$$
 |p(z)|\le (|z|+2k)^{k-1}\sum_{j=0}^{k-1}\frac1{j!(k-1-j)!}
 =\frac{[2(|z|+2k)]^{k-1}}{(k-1)!}
 \le [C(1+|z|/k)]^k .
$$
For $|x|\ge B$ and $|y|\le1$ we obtain
$$
 |F(x+iy)|\le(1+|x|)^{-6}\exp(-B/2+C D_k).
$$
Indeed, for $B\le|x|\le100B$ the logarithmic cost of the polynomial is $O(k\log(eX/k))$, and (16) with $G_B(x)=0$ costs $O(R^2)$ beyond $-B/2$. As in §9.3 the sinc power is bounded on this strip and above $100B$ gains the factor $(100B/|x|)^L$. This absorbs the extra growth $(|x|/(100B))^{k+6+C\log B}$ from the polynomial, the required decay and the product estimate.

Paley–Wiener and the approximation of §9.3 now apply. For the physical inverse $f$, evaluation at an $x_j$ attaining the maximum of $|p|$ gives
$$
 \sqrt R\,\|f\|_2\ge |F(x_j)|\ge\exp(-C(k+R^2)).
$$
The samples at all sites of absolute height at most $B$ vanish. The exterior bound and the unit interval count give
$$
 \sum_\rho |F(z_\rho)|\le C\exp(-B/2+C D_k)
 \le \exp(-2\pi X+C' D_k)\|f\|_2.
$$
The comparison of the first and last expressions is homogeneous, so it holds on the whole subspace. The modulus of the paired quadratic sum is at most the square of this sum of absolute values. This proves the claimed absolute form estimate and the first inequality of (21) by the min–max principle.

For a smooth test $v$ supported inside the aperture, its transform satisfies $|\widehat v(\bar z_\rho)|\le\sqrt R\,e^{R/4}\|v\|_2$. Hence polarization of the explicit formula gives
$$
 |Q(f,v)|\le\exp(-2\pi X+C D_k)\|f\|_2\|v\|_2 .
$$
Density of the smooth form core extends this estimate to the form domain. Thus $f$ belongs to the operator domain and $\|A_R f\|_2\le\exp(-2\pi X+C D_k)\|f\|_2$. Applying min–max to the form $\|A_R f\|_2^2$ of $A_R^2$ proves the second inequality of (21).

In particular for each fixed $0<\epsilon<2\pi$ there is $c_\epsilon>0$ such that at least $c_\epsilon X$ eigenvalues lie in $[-e^{-(2\pi-\epsilon)X},e^{-(2\pi-\epsilon)X}]$ for all sufficiently large $R$. Take $k=\lfloor\alpha X\rfloor$ with $\alpha>0$ small enough, using $\alpha\log(e/\alpha)\to0$. On a nonnegative aperture the first inequality gives the stronger upper endpoint $e^{-(4\pi-\epsilon)X}$ for this many eigenvalues.

### 9.7 Why the height estimate cannot be reversed using only the zero count

Fix $c>0$ and $0<A<4\pi e^c$. In a comparison problem one may keep **all actual sites** of absolute height at most $A e^R$ and the same two main terms of the zero count, yet force a negative test at length $R+c$. Choose $A<t_0<4\pi e^c$ and add the quartet of sites $\pm t_0 e^R\pm i/10$. The unit count and the uniform remainder in (15) change by at most four. The proof of (10) through §9.4 only needs the symmetric sites in the strip with those counting estimates, the paired form on smooth compact tests and the elementary support approximation. In the comparison problem simply define the form on smooth tests by this paired sum. The smoothing limit for the constructed test follows from site decay alone. Thus the same constants, enlarged absolutely if necessary, would bound $G_b(t_0e^R)$ by $O(R^2)$ at length $R+c$ if that form were nonnegative. The left side grows at least as a positive constant times $e^R$. This is a contradiction.

The comparison family varies with $R$ and has a different completion. In particular it need not have the same Weil distribution even at short lengths. It refutes an inference using only the low divisor and the count. It does not refute continuation using additional structure of the actual zeta input. The outstanding question is to exclude a finite first singular length for that exact distribution.
