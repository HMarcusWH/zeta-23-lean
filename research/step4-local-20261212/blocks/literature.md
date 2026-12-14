# One pole evaluation before the first loss of local Weil positivity

**Scope.** This is an independent spectral reduction and an estimate at a hypothetical first zero of the local form. It proves a lower bound for a single inverse quadratic form at that endpoint. The upper that would exclude the endpoint remains open here. The argument does not assume any arithmetic proof of RH. It uses the full pole-inclusive Weil form. The pole evaluation vanishes identically on the strictly pole-neutral slices, so substituting those slices would destroy the test.

## 1. The input and the resulting criterion

Use the convention of [Window §1, equation (2)](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/advances/study/continuation/Window.md). An aperture $L$ means support in $[0,L]$. Write
$$
 F(z)=\int f(x)e^{izx}\,dx,\qquad \ell(f)=F(i/2)=\int_0^L e^{-x/2}f(x)\,dx .
$$
Let $Q_L$ be the local Weil form with bottom $\lambda_L$ in physical $L^2$. The form domain consists of functions extended by zero with
$$
 \|f\|_{\log}^2=\int_{\mathbb R}\log(2+|t|)|F(t)|^2\,\frac{dt}{2\pi}<\infty .
$$
For $\lambda_L>0$ define
$$
 J(L)=\sup_{f\ne0}\frac{|\ell(f)|^2}{Q_L(f)} .
$$
This is $e^{-L/2}J_{L/2}(i/2,i/2)$ in the centered kernel notation of [Suzuki, The local Weil explicit formula and related structures, §§1–3](https://arxiv.org/pdf/2611.33001#page=4), by translation. Theorem 1.3 there uses a uniform bound for all real evaluation points.

**Endpoint estimate.** Suppose RH fails. There is a first finite $R>0$ with $\lambda_R=0$ and $\lambda_L>0$ for $0<L<R$. Then
$$
                 J(R-h)\ \ge\ c_R/h\qquad (0<h<h_R).                 \tag{1}
$$
In particular either one of the following assertions is equivalent to RH. In each, quantify over all finite $R>0$ such that $\lambda_L>0$ for $0<L<R$.

* $\displaystyle\liminf_{h\downarrow0} h\,J(R-h)=0$.
* $\displaystyle\int_0^R J(L)\,dL<\infty$.

Section 6 gives a finite test on a dyadic mesh. Its version (8) uses only strictly positive regularized matrices, with no test of the signs or nullities of the original matrices. The estimate (1) is one-sided. No upper of order $1/h$ is asserted at a singularity.

## 2. First endpoint and selection of the pole

Here are details of the operator facts used in the proof. The explicit formula in [Suzuki (1.2)–(1.3)](https://arxiv.org/pdf/2611.33001#page=1) and the project formula above give
$$
 Q_L(f)=\int |F(t)|^2D(t)\frac{dt}{2\pi}
          -\langle Tf,f\rangle
          +2\Re\{F(i/2)\overline{F(-i/2)}\},                     \tag{2}
$$
where $D(t)=\Re\psi(1/4+it/2)-\log\pi$, $\psi=\Gamma'/\Gamma$, and $T$ sums the translations by $\pm\log n$ with weights $\Lambda(n)/\sqrt n$. For a fixed finite $R$ only finitely many translations contribute on lengths at most $R$. Write $P$ for restriction to $[0,R]$ after zero extension. On this interval the operator in (2) has the form
$$
 A=H_R+P B P,\qquad
 Hf(x)=\int_{\mathbb R}\big(f(x)-f(x+y)\big)k(|y|)\,dy,\qquad
 k(s)=\frac{e^{s/2}}{e^s-e^{-s}} .
$$
Here $H_R$ denotes the operator of the restricted form of $H$, and $B$ is convolution by a finite real even signed measure. Indeed the digamma integral gives
$$
 m(t)=2\int_0^\infty(1-\cos(ts))k(s)\,ds=D(t)-D(0)=\log(2+|t|)+O(1).
$$
Thus $B$ includes $D(0)$ times the point mass at zero, the negative prime-power atoms through $e^R$ and the density $2\cosh(y/2)$ on $[-R,R]$. The form of $H$ equals
$$
 \mathcal E(f)=\frac12\iint |f(x)-f(y)|^2 k(|x-y|)\,dx\,dy .
$$
In particular the form norm after adding a sufficiently large multiple of $\|f\|_2^2$ is equivalent to $\|\cdot\|_{\log}$. Smooth functions with support in the open interval are a core by contracting the interval slightly and then mollifying. Contraction tends strongly to the identity in this weighted Fourier norm by boundedness of dilations near one and density. Bounded sets in this norm with common compact support are precompact in $L^2$, by truncating the frequency range and using the Hilbert–Schmidt property of the resulting restricted Fourier transform.

Consequently $\lambda_L$ is attained and is nonincreasing under enlargement. Its left continuity follows by the core property. Right continuity follows by compactness of normalized minimizers on slightly longer intervals and lower semicontinuity of the form. It is positive for small $L$, since a unit vector has $|F|^2\le L$ on every fixed low band and $D(t)\to+\infty$, while the other terms are bounded uniformly on lengths at most one.

If RH holds, the explicit formula gives nonnegativity at all lengths. A nonzero null vector would yield infinitely many linearly independent null translates on a slightly longer interval, contradicting finite dimensionality of its null space. Independence follows from the linear independence of exponentials after Fourier transform. Thus $\lambda_R>0$ at every finite $R$ and $J(L)\le1/\lambda_R$ for $L\le R$.

If RH fails, Weil's criterion gives a negative smooth test. Equivalently, if all lengths were nonnegative, the pairings of translates of any fixed smooth test with itself would be bounded by its quadratic value. Choose a real even bump whose bilateral transform is nonzero at a given right site $w=\rho-1/2$, for example by shrinking its support. The Laplace transform for nonnegative translation distance of these bounded pairings would be holomorphic on $\Re z>0$. On $\Re z>1/2$ it is the sum of the fractions with denominators $z-w'$ and numerators the multiplicities times the squared bilateral transforms at the distinct sites $w'$. Smoothness and the zero count give normal convergence off the poles. The nonzero residue at $w$ contradicts holomorphy. Existence of the first $R$ now follows.

At this $R$, take a nonzero null vector $u$, with transform $U$. One can ensure $U(i/2)\ne0$. Indeed, if $U(z_0)=0$ for $z_0=i/2$, the quotient $V(z)=U(z)/(z-z_0)$ is the transform of a compactly supported $H^1$ function $v$ on the same interval. Solve $(i\partial_x-z_0)v=u$ with zero value on the left. The vanishing moment gives zero value on the right, and $v'$ also has finite logarithmic norm. The transforms $(z-z_0)V$ and $(z-\bar z_0)V$ have identical quadratic value in (2). The absolute values on the real axis agree, as do the autocorrelations by Fourier inversion. Both pole products vanish. Hence both vectors are null. Their difference makes $v$ null as well, since null vectors of a nonnegative form constitute a linear space. Repeat until the finite order of vanishing has been removed. The same proof works at an arbitrary fixed nonreal point by observing that the two pole products are identical. In what follows use the pole $i/2$.

There is a further restriction on the null space. Repeating division at any available nonreal root must terminate after finitely many steps. Otherwise successive transforms $U,U/(z-z_1),U/((z-z_1)(z-z_2)),\dots$ would be linearly independent null vectors, by clearing denominators and comparing degrees. This contradicts finite dimensionality. Thus a nonzero null transform can be chosen with only real roots. For two distinct real roots $r,s$ of this transform, $U/(z-r)$ and $U/(z-s)$ are form-orthogonal. In the polarized autocorrelation their product is the same as for $U$ paired with $U/((z-r)(z-s))$, which vanishes by nullity. The quotients belong to the same form domain by the first-order argument above, also valid at real roots. Equality of the products on the real axis gives equality of the entire autocorrelation transforms and hence of the pole products as well.

## 3. Boundedness and boundary decay of a null vector

First $u$ is bounded. Truncate the jump kernel to $|y|>\epsilon$, writing $H_\epsilon$ for the resulting bounded operator with multiplier $m_\epsilon$ and $A_\epsilon$ for the compression of $H_\epsilon+B$. These forms increase to the form of $A$ as $\epsilon\downarrow0$. For fixed $t>0$,
$$
 e^{-t A_\epsilon}\longrightarrow e^{-tA}\quad\text{strongly}.
$$
For detail, add a common constant $b>\|B\|+1$ to the operators, using total variation for the convolution bound. The resolvents applied to any vector $v$ minimize the corresponding shifted forms minus $2\Re\langle v,f\rangle$. The minimizers are bounded. For a weakly convergent subsequence take lower bounds by each fixed earlier form and then its increasing limit, and use the limiting minimizer as a competitor. This identifies the weak limit and gives convergence of the minima. The uniform quadratic lower bound by the identity then gives strong convergence of the minimizers. Polynomial approximation of the exponential as a continuous function of the shifted inverse, with value zero at inverse argument zero, proves the assertion.

If $|B|$ denotes convolution by the variation measure, expansion of the exponentials as power series after removing the scalar jump rate gives the pointwise domination
$$
 |e^{-tA_\epsilon}f|\ \le\ P e^{-tH_\epsilon}e^{t|B|}|f|.
$$
Each compressed positive convolution step is bounded by the unrestricted step on nonnegative functions, and unrestricted convolutions commute. On the right one has strong $L^2$ convergence by Fourier multiplication. Passing to an almost everywhere convergent subsequence proves the same domination with no cutoff. Choose $t=1$. The multiplier $e^{-m}$ lies in $L^2$, so the right side maps $L^2$ to $L^\infty$ by Cauchy–Schwarz. As $e^{-A}u=u$, this proves boundedness. Also $H_R u=-PBPu$ is bounded on the interval.

We next show, with $d(x)=\min(x,R-x)$ and a sufficiently large fixed $M$,
$$
                  |u(x)|\ll_R (\log(M/d(x)))^{-1/2}             \tag{3}
$$
almost everywhere, allowing dependence on the chosen null vector. Here is a barrier proof. Set $g(t)=(\log(M/t))^{-1/2}$ and $b(x)=g(d(x))$ on the interval, zero elsewhere. Take $r<\min(R/4,1/4)$ fixed. Choose $M$ large enough that $g\le1$ and $g$ is increasing and concave on $[0,R]$ with $g(0)=0$. This bounded function of bounded variation has finite jump energy. Its jump operator gives $H_R b$ by the pointwise integral inside the interval. Indeed the absolute integrals there are $O_R(1+|\log d(x)|)$, using the derivative on jumps shorter than $d(x)/2$ and boundedness on the rest. This suffices for convergence in $L^2$ of the truncated integrals.

For $d=d(x)<r$, jumps shorter than $d$ have nonnegative combined contribution by concavity. From $d$ to $r$ the combined integrand before multiplication by $k(s)$ is $2g(d)-g(d+s)\ge 2g(d)-g(2s)$. Use $k(s)=1/(2s)+O(1)$ there and bound the longer jumps by integrability. This gives
$$
 H_R b(x)\ \ge\ g(d)\log(r/d)
      -\sqrt{\log(M/(2d))}+\sqrt{\log(M/(2r))}-C_r .
$$
The constant is independent of $M$. The first two terms together tend to zero as $d\downarrow0$. Fix $M$ sufficiently large. It follows that $(H_R+1)b\ge1$ throughout a small boundary layer. Choose $C$ large so that $Cb$ dominates the absolute real and imaginary parts of $u$ on the remaining interior, and $C\ge\|(H_R+1)u\|_\infty$. Each of $w=Cb\pm\Re u,Cb\pm\Im u$ satisfies $(H_R+1)w\ge0$ on the boundary layer. Its negative part $w_-$ belongs to the form domain and vanishes on the interior. Testing against it gives $0\le\langle(H_R+1)w,w_-\rangle\le-\|w_-\|_2^2$ by the jump formula. This proves (3).

## 4. Cost of cutting off the endpoint

Let $v_h=u\mathbf1_{[R-h,R]}$. Both $v_h$ and $u-v_h$ belong to the form domain, since the extra jump interactions across a single cut of a bounded function are integrable. Nullity of $u$ gives
$$
 Q_{R-h}(u-v_h)=Q_R(v_h)=-Q_R(u-v_h,v_h).
$$
The contribution of $B$ to this mixed term is $O(h)$ by boundedness and finite variation. The two supports are disjoint. Thus the jump contribution in absolute value is bounded by
$$
 \int_{R-h}^R |u(x)|\int_0^{R-h} k(x-y)|u(y)|\,dy\,dx .
$$
For $s=x-y<h$ one can use just boundedness, since $\int_0^h\log(h/t)\,dt=h$. For $h\le s<r$ use (3) to bound the two factors by $C g(h)$ and $C g(2s)$ respectively. The integral of $g(2s)/s$ from $h$ to $r$ is $O(\sqrt{\log(M/h)})$. The resulting product is bounded. The part $s\ge r$ costs $O(h)$. Thus $Q_R(v_h)=O(h)$, and also $\|v_h\|_{\log}^2=O(h)$ since $\|v_h\|_2^2=O(h)$. As $\ell(u-v_h)\to\ell(u)\ne0$, the quotient proves (1).

## 5. The same cost on uniform step functions

One can stay inside the strictly positive range and use a finite Toeplitz matrix. First the null vector satisfies
$$
 \|u-\tau_su\|_{\log}^2\ll |s|,
 \qquad
 \|u-\tau_su\|_2^2\ll |s|/\log(1/|s|)                           \tag{4}
$$
for sufficiently small $|s|$, with $\tau_su(x)=u(x-s)$. Use the enlarged interval containing both supports, with a common bounded convolution term as in §2 for length $R+1$. In $Q(u,\tau_su)$ the part of the second input inside $[0,R]$ gives zero by nullity. The exterior strip has width $|s|$ and the estimate in §4 applies again. In the short-jump portion the integral across the interface is $O(|s|)$. For distances $t\ge |s|$ up to $r$, the exterior and interior factors are bounded by $C g(|s|)$ and $C g(2t)$. Hence $|Q(u,\tau_su)|\ll|s|$. By translation invariance $Q(u-\tau_su)\ll|s|$. In (2) absorb the bounded convolution term into $D$ at sufficiently high frequencies. On the fixed low band the $L^2$ error squared is $O(s^2)$ by the translation multiplier. This proves the first inequality of (4). For the second split again at $|t|=|s|^{-1/4}$. The low part costs $O(|s|^{3/2})$, and on the complementary band remove the logarithmic weight.

Let $\Pi_h$ average on the full grid $[jh,(j+1)h)$, $j\in\mathbb Z$. Then
$$
                      \|u-\Pi_hu\|_{\log}^2\ll h .              \tag{5}
$$
Indeed, the variance formula summed over the cells and (4) give $\|u-\Pi_hu\|_2^2\ll h/\log(1/h)$. For jumps of length at least $h$ this already costs $O(h)$ in the energy of the error. For $0<s<h$ use (4) and the exact step-function identity
$$
 \|\Pi_hu-\tau_s\Pi_hu\|_2^2
  =(s/h)\|\Pi_hu-\tau_h\Pi_hu\|_2^2
  \le (s/h)\|u-\tau_hu\|_2^2 .
$$
Integration against $k(s)\ll1/s$ gives $O(h)$, proving (5).

Set $j=\lfloor R/h\rfloor-1$. Drop all cells of $\Pi_hu$ to the right of $jh$. At most two nonzero cells are dropped, with amplitudes $O(g(2h))$ by (3). A cell indicator has squared logarithmic norm $O(h\log(1/h))$, directly by the jump integral and its two endpoints. Hence the remaining step function $p_h$ has $\|u-p_h\|_{\log}^2\ll h$. It follows that
$$
 Q_{jh}(p_h)=Q_R(u-p_h)\ll h,\qquad
                |\ell(p_h)|\ge |\ell(u)|/2                     \tag{6}
$$
for all small $h$. In particular the blowup is visible with just a bounded number of grid cells between the end of the tested support and the first singular aperture.

## 6. A finite, one-column test

Put $h=2^{-m}$, $b_i=h^{-1/2}\mathbf1_{[ih,(i+1)h)}$ and form
$$
 T_j=(Q(b_i,b_k))_{0\le i,k<j},\qquad
 v_j=\left(2h^{-1/2}(1-e^{-h/2})e^{-ih/2}\right)_{0\le i<j}.
$$
Here $i$ in the exponential is the **integer index**, so the vectors are real. The matrix is real symmetric Toeplitz by translation invariance. Its entries can be evaluated directly by applying the Weil distribution to the shifted triangle $(1-|x|/h)_+$. The integral at zero converges by Lipschitz continuity and the sum over prime powers is finite. Thus the test needs no zero as data.

For each fixed positive integer $M$, let $j_m$ be the largest index $j\le M/h$ for which $T_j$ is strictly positive definite. The positive indices form an initial segment since these are leading principal submatrices. If the set is empty set the following scalar to zero, a convention immaterial as $m\to\infty$.
$$
                     S_m(M)= h\,v_{j_m}^{T}T_{j_m}^{-1}v_{j_m}.
$$
Then
$$
 \boxed{\quad\mathrm{RH}\quad\Longleftrightarrow\quad
      \forall M\in\mathbb N_{>0},\quad
            \liminf_{m\to\infty} S_m(M)=0.\quad}               \tag{7}
$$
Under RH the stronger bound $S_m(M)\le h/\lambda_M$ holds. If RH fails, take any fixed integer $M>R$. The matrix for the index $j$ in (6) is strictly positive, since $jh<R$. On a positive section the inverse quadratic form is the supremum of $|\ell(f)|^2/Q(f)$ over its step functions. This supremum increases through nested positive sections. Therefore (6) yields $S_m(M)\ge c_R>0$ for every sufficiently large $m$. Neither a rate of convergence to a negative eigenvalue nor a decision on equality at $R$ has been used. The formulation uses exact positive definiteness. No finite precision rule for deciding an exactly zero pivot is assumed.

Equivalently, on the last positive section one seeks positive semidefiniteness of
$$
                 T_{j_m}-C h\,v_{j_m}v_{j_m}^{T}
$$
at arbitrarily large mesh levels for each fixed $M$ and each $C>0$. This follows from congruence by the inverse square root. In this direction the difficult estimate is an upper on the inverse form **while the original section is still positive**. Positive definiteness alone gives no uniform rate for that inverse.

For a concrete bounded range, [WeilWindow](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/advances/proofs/WeilWindow.md) gives $S_m(M)\le h e^{40001}$ on its stated inputs for $M\le17/4$, also allowing real $M$ with the natural floor. This uses the complete form and approximation in the form norm. The bound is uniform in mesh level. The missing assertion is the extension to each fixed $M$ without a maximum aperture.

### A regularized sum with no positivity guard

There is a version that uses every section, with no need to identify the last positive one. Write
$$
 U_m(M)=\sum_{j=1}^{\lfloor M/h\rfloor}
                 h^2 v_j^T(T_j^2+h^2 I_j)^{-1}v_j .
$$
All inverses exist with norm at most $h^{-2}$ regardless of the signs of the original sections. The summands lie in $[0,1]$ since $\|v_j\|^2\le\int_0^{jh}e^{-x}\,dx\le1$ by Bessel's inequality. One has
$$
 \boxed{\quad\mathrm{RH}\quad\Longleftrightarrow\quad
   \forall M\in\mathbb N_{>0},\quad
           \liminf_{m\to\infty} U_m(M)=0.\quad}                \tag{8}
$$
Indeed if $\lambda_M>0$ the sum is at most $Mh/\lambda_M^2$. If RH fails, fix an integer $M>R$ and use the particular $j$ in (6). In coordinates write $p$ for the coefficients of $p_h$, so $\|p\|\le C$, $|v_j^T p|\ge c>0$ and $0\le p^*T_j p\le C h$. Write $E$ for the spectral projection of this positive section on $[0,Kh]$. Then
$$
      \|(I-E)p\|^2\le C/K,\qquad
      |v_j^T E p|\ge c-\sqrt{C/K}\ge c/2
$$
for one fixed sufficiently large $K$. Thus $\|E v_j\|\ge c/(2C)$, and the single summand for $j$ is at least $c^2/(4C^2(1+K^2))$ for all sufficiently large $m$. All other summands are nonnegative. This proves (8). It shows why the regularization scale and the absence of an averaging factor in the sum both matter. The known window bounds give $U_m(M)\le M h e^{80002}$ for $M\le17/4$. Extending the vanishing lower limit to arbitrary fixed $M$ is an unresolved spectral upper.

## 7. Scope of recent related results

* [Suzuki, November 2026, Theorems 1.1–1.3](https://arxiv.org/pdf/2611.33001#page=3) supplies the local spectral and canonical-system context. The new argument above uses the explicit formula and gives a single nonreal test with a quantitative endpoint obstruction.
* [Suzuki, October 2026, Theorems 1.1–1.2](https://arxiv.org/pdf/2610.32704#page=1) assumes RH for convergence of the local eigenvalues and spectral functions. Invoking that conclusion would not establish (7) independently.
* [Connes and Kastoris, December 2026](https://arxiv.org/abs/2612.11934) estimate the minimum from **above** by an exponentially small positive trial energy. Such an upper is compatible with a zero or negative minimum and supplies no upper for the inverse in (7).
* [Andrews, Connes and La Gatta, November 2026](https://arxiv.org/abs/2611.13129) examine the prolate approximation, numerical spectrum and conditional reduction to a finite-dimensional Schur complement. Control away from a finite exceptional space still requires an estimate on that space.
* [Sen, December 2026](https://arxiv.org/abs/2612.12497) studies boundary regularity for the Dirichlet logarithmic Laplacian. The related square-root logarithmic scale in (3) is derived directly here for the digamma multiplier and the bounded signed convolution term. No boundary regularity theorem for an unperturbed operator is presumed to cover the prime shifts.
* [Connes, Consani and Moscovici, Zeta spectral triples](https://ems.press/books/elm/323/6477) distinguish finite self-adjoint models from the convergence assertion. The present argument does not infer positivity from a finite model's real spectrum.
* The project's [Leakage §7](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/transfer/Leakage.md) also has a rank-one test. It uses an analytic germ and growing Taylor order. Formula (7) uses the geometric prime-side Weil distribution on bounded intervals and a fixed pole vector. They give different finite problems. A claim of independent closure would require the unbounded quantifiers in one of them.
