# Native Step 4 research delta — exact pair arithmetic and parity interpolation

1 December 2026. A paper argument conditional on the stated inputs. The strict signed estimate remains open.

## 1. Exact objects and inherited estimates

Retain the complete shells and actual weights from [Paper XXIX](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/papers/2026-11-26/Paper_XXIX_Signed_Mobius_Survivor_Energies_Opposed_Parity_Stopping_Covers_v0_2_PROOFREAD.pdf). Write

$$
a=\sup_{\rho}|\Re\rho-1/2|,\quad \beta=1/2+a,\quad
T=\log Y,\quad y=y_Y=\lceil\log_2Y\rceil^2.
$$

Here $\rho$ ranges over actual nontrivial zeta zeros, and the zero-adjoined convention can be retained. Write $\mu_y(n)=\mu(n)\mathbf1_{p\mid n\Rightarrow p>y}$. A complete shell is $[V,2V)$ with $V=2^\ell$, $Y^{99}<V^{100}$, $2V\le Y+1$. The actual occupied whole-coarse cells are $W_Y$. At depth $k$ the weight is $2^{-\ell-k}$, and the sum of weights on a shell level is at most $2^{s_Y}/V$, where $s_Y=\lceil\sqrt{\lfloor\log_2Y\rfloor}\rceil$. There are at most $O(T^2)$ shell-level combinations and $2^{s_Y}=Y^{o(1)}$.

Define

$$ f_J=\sum_{n\in J}\mu_y(n),\qquad E_\square(Y)=\sum_{J\in W_Y}w_J f_J^2. $$

The previous paper-level pass reconstructs the separate signed energy rates and hence the bipolar rate $\log(1+E_\square)/(2T)\to a$ using [Paper X](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/papers/2026-11-21/Paper_X_Exact_Native_Logarithmic_Window_Rates_2026-10-27_v0_2_PROOFREAD.pdf) and the original source. In this delta that rate is an explicitly inherited paper-level input, not a fresh compiler receipt. The arithmetic estimate below uses the classical supremum-relative Mertens estimate also retained in Paper XXIX:

$$ M(x)=\sum_{n\le x}\mu(n)=O_\epsilon(x^{\beta+\epsilon})\quad(\epsilon>0). $$

It makes no assumption that $a=0$. No attributed terminal arithmetic estimate is used in the displayed deductions.

For any integer $q\ge1$, define $\mu_{y,q}(n)=\mu_y(n)\mathbf1_{(n,q)=1}$. Exact Dirichlet convolution with the smooth-integer indicator for primes in $\{p\le y\}\cup\{p:p\mid q\}$ gives, for fixed $\epsilon>0$,

$$
\left|\sum_{n\le x}\mu_{y,q}(n)\right|
\ll_\epsilon x^{\beta+\epsilon}Y^{o_\epsilon(1)}q^\epsilon.\tag{1}
$$

Indeed the reciprocal mass of the smooth indicator is $\prod_{p\le y\text{ or }p\mid q}(1-p^{-\beta-\epsilon})^{-1}$. The first factor costs $Y^{o(1)}$ since $y=O(T^2)$ and $\beta+\epsilon>1/2$. For the other factor, for all sufficiently large $p$ its log is at most $\epsilon\log p$, with the finitely many smaller primes contributing a fixed constant. This establishes uniformity in $q$, including $q$ selected from the actual factorization domain. Difference two prefixes to obtain the interval version. For $\beta=1$, trivial counting suffices as well.

## 2. Exact signed common-divisor decomposition

For an actual cell $J$, set

$$ C_d(J)=\sum_{n,m\in J\,;\,(n,m)=d}\mu_y(n)\mu_y(m). $$

Ordered pairs, including the diagonal, are retained. The energy is exactly $f_J^2=\sum_d C_d(J)$. The summand vanishes unless $d$ is rough squarefree. Otherwise put $n=du,m=dv$. Both $u,v$ are coprime to $d$, and $\mu(d)^2=1$. The coprimality condition on $u,v$ has the exact expansion $\mathbf1_{(u,v)=1}=\sum_{r\mid u,v}\mu(r)$. Hence

$$
C_d(J)=\sum_{\substack{r\le 2V/d\\r\text{ rough squarefree}\\(d,r)=1}}
\mu(r)\left(\sum_{\substack{drm\in J\\(m,dr)=1}}\mu_y(m)\right)^2.\tag{2}
$$

There is no independence approximation. A term with a nonsquarefree or excluded factor has zero contribution. The integer interval $drm\in J$ uses the exact ceil/floor endpoints. Factoring $\mu(r)^2=1$ leaves the single inclusion-exclusion sign $\mu(r)$. Individual $C_d(J)$ need not be nonnegative.

### 2.1 Strict power saving for large common divisors

Assume $a>0$ for contradiction. Apply (1) with $q=dr$ to the inner interval of (2). Uniformly over $J\subset[V,2V)$,

$$
\left|\sum_{drm\in J,(m,dr)=1}\mu_y(m)\right|
\ll_\epsilon V^{\beta+\epsilon}(dr)^{-\beta}Y^{o_\epsilon(1)}.
$$

The $q^\epsilon$ exclusion cost is paid by the cofactor denominator. For $D\ge1$, taking absolute values after exact inclusion-exclusion gives

$$
\sum_{d>D}|C_d(J)|
\ll_{a,\epsilon} V^{2\beta+2\epsilon}Y^{o_\epsilon(1)}D^{-2a},\tag{3}
$$

using $\sum_{r\ge1}r^{-2\beta}<\infty$ and $\sum_{d>D}d^{-2\beta}\ll_a D^{1-2\beta}$. Constants need not be uniform as $a\downarrow0$.

Multiply by the actual weights, sum levels and complete shells, and use $V\le Y$ and the weight sum above. The resulting signed large-GCD allowance is

$$
\sum_{J\in W_Y}w_J\sum_{d>D}|C_d(J)|
\ll_{a,\epsilon}Y^{2a+2\epsilon+o_\epsilon(1)}D^{-2a}.\tag{4}
$$

For fixed $0<\delta<1$, put $D=Y^\delta$, then choose $\epsilon<a\delta/4$ before the horizons. The right side has exponent strictly less than $2a$, indeed at most $2a-a\delta$ eventually with enlarged constant. This is a true paid saving on the actual **large-common-divisor sector**, conditional on the actual displacement-relative estimate (1), not a saving on the full signed energy.

Define the retained signed quantity

$$ E_{\le D}(Y)=\sum_{J\in W_Y}w_J\sum_{d\le D}C_d(J). $$

It is not a square by definition. Under $a>0$, the inherited full energy rate and (4) imply eventual positivity of $E_{\le D}$ and $\log(1+E_{\le D})/(2T)\to a$. A strict cofinal upper on this exact retained quantity would therefore close RH, but is OPEN. Do not equate $D=Y^\delta$ with $D=1$; the limit $\delta\downarrow0$ does not prove that the primitive part alone supplies the whole localized energy. At $a=0$ the convergent-tail argument is replaced by finite harmonic logarithms, and no positive-power contraction is needed.

The primitive sector admits another exact expression: if $(n,m)=1$ and both are rough squarefree, $\mu_y(n)\mu_y(m)=\mu_y(nm)$. Grouping by $v=nm$ yields $C_1(J)=\sum_v\mu_y(v)r_J(v)$ where $r_J(v)$ counts ordered primitive factorizations with both factors in $J$ (one may restrict to squarefree $v$). This is an arithmetic weighted sum on products up to $4V^2$, not an unrestricted Mertens sum. A divisor-count upper for $r_J$ does not bound the signed sum through (1). This is the surviving balanced-product correlation obstacle.

## 3. Analytic no-go for positive common-divisor masks

Fix $y\ge4$. For nonnegative weights $w(d)$ of subpower growth ($w(d)\ll_\epsilon d^\epsilon$ for every $\epsilon>0$), consider the actual two-variable Dirichlet series

$$
F_{y,w}(s,t)=\sum_{n,m\ge1}\frac{\mu_y(n)\mu_y(m)w((n,m))}{n^sm^t}.
$$

Initially $\Re s,\Re t>1$. Exact gcd partition gives

$$ F_{y,w}(s,t)=D_y(s)D_y(t)H_y(s,t)G_{y,w}(s,t),\tag{5} $$

where

$$ D_y(s)=\zeta(s)^{-1}\prod_{p\le y}(1-p^{-s})^{-1}, $$

$$ H_y(s,t)=\prod_{p>y}\frac{1-p^{-s}-p^{-t}}{(1-p^{-s})(1-p^{-t})}, $$

$$ G_{y,w}(s,t)=\sum_{d\text{ rough squarefree}}\frac{w(d)d^{-s-t}}{\prod_{p\mid d}(1-p^{-s}-p^{-t})}. $$

Proof: for a given gcd $d$, the two primitive cofactors have local possibilities neither includes $p$, only the first, or only the second; the Euler factor is $1-p^{-s}-p^{-t}$ for each $p>y,p\nmid d$. At $p\mid d$, both cofactor exponents vanish. Multiply by $d^{-s-t}$ and sum. Factoring the primitive Euler product gives (5).

Both $H_y$ and $G_{y,w}$ are holomorphic on $\Re s,\Re t>1/2$. For $H_y$, its local ratio is $1-p^{-s-t}/((1-p^{-s})(1-p^{-t}))$; the deviations sum absolutely uniformly on compact subsets. Since $p>y\ge4$, $|p^{-s}|+|p^{-t}|<1$, so there are no zero factors and the product is nonvanishing. For $G$, on any compact set the reciprocal product over primes dividing $d$ is $O_\epsilon(d^\epsilon)$ by bounding sufficiently large factors by $p^\epsilon$ and absorbing finitely many small factors. Combined with the subpower bound on $w$, the series converges normally because $\Re(s+t)>1$. Thus (5) gives a meromorphic continuation in the stated domain.

Let $\rho$ be an actual zeta zero with $\sigma=\Re\rho>1/2$ and multiplicity $m$. Let

$$ c_{\rho,y}=\frac{m!}{\zeta^{(m)}(\rho)}\prod_{p\le y}(1-p^{-\rho})^{-1}\ne0. $$

At $(s,t)=(\rho,\bar\rho)$, the nonzero factors of $H_y$ are positive real numbers,

$$ H_y(\rho,\bar\rho)=\prod_{p>y}\frac{1-2p^{-\sigma}\cos(\Im\rho\log p)}{|1-p^{-\rho}|^2}>0. $$

Every summand of $G_{y,w}(\rho,\bar\rho)$ is nonnegative, and at least one is positive if $w$ is nonzero on the rough squarefree domain. Therefore

$$
\boxed{\lim_{(s,t)\to(\rho,\bar\rho)}(s-\rho)^m(t-\bar\rho)^mF_{y,w}(s,t)
=|c_{\rho,y}|^2H_y(\rho,\bar\rho)G_{y,w}(\rho,\bar\rho)>0.}\tag{6}
$$

This covers the primitive mask $w(d)=\mathbf1_{d=1}$, the ordinary energy pair domain $w=1$, and nonnegative cutoff masks retaining $d=1$. The leading polar product cannot vanish from that filtering alone. For the actual growing $y=y_Y$, fixed $\rho$, $w(1)=1$, and a uniform subpower bound on $w$, the coefficient in (6) is bounded above and below by subpower factors in $Y$ (constants may depend on $\rho$). Indeed $H_y(\rho,\bar\rho)\to1$, $G\ge1$ and its upper is uniformly bounded, and the modulus and reciprocal of the finite Euler product in $c_{\rho,y}$ have logs $O_\rho(\sum_{p\le y}p^{-\sigma})=o(T)$.

**Scope restriction:** (6) is a statement about a two-variable Dirichlet series, not an automatic lower bound on any localized same-cell statistic or one-sided survivor product. No unjustified passage from the global pole to a cofinal localized upper is made. It rules out annihilation of the pole merely by nonnegative gcd masking, not every possible signed cancellation argument. Compare the earlier finite primitive Euler/cosine multiplier in Paper XXIX's appendix.

## 4. Exact finite interpolation of true parity

The next attempt was to replace the signs by integer evaluations of a genuine unsigned factor-count polynomial, not synthetic signs.

For fixed $Y$, arbitrary real observation weights $h_n$ supported on $1\le n\le Y$, and the actual rough squarefree population, let

$$ P_Y(z)=\sum_{n\le Y}\mu_y(n)^2h_nz^{\omega(n)}. $$

Use the convention $z^0=1$, including $z=0$. Since every prime factor exceeds $y$, $\deg P_Y\le D=\lfloor\log Y/\log y\rfloor$. The exact identity

$$ P_Y(-1)=\sum_{j=0}^D(-1)^j{D+1\choose j+1}P_Y(j)\tag{7} $$

follows from $\Delta^{D+1}P_Y(-1)=0$. The left side is precisely $\sum_{n\le Y}\mu_y(n)h_n$. The absolute interpolation norm is $2^{D+1}-1=\exp(O(T/\log T))=Y^{o(1)}$.

This means a sufficiently strong uniform estimate on suitably centered positive-integer observations $P_Y(j)$, with the entire center combination accounted for, would transfer to parity with no fixed power cost from the interpolation itself. The actual hard estimates are the positive-integer evaluations, not the finite interpolation.

There is a second exact version: take the generalized rough divisor coefficients of $Z_y(s)^z$, where $Z_y(s)=\zeta(s)\prod_{p\le y}(1-p^{-s})$. Each prime-power coefficient is $\binom{z+e-1}{e}$ and its polynomial degree is $e$, so the degree at a rough $n\le Y$ is at most $\Omega(n)\le D$. At $z=-1$ these coefficients are exactly $\mu_y(n)$, including zeros at nonsquarefree integers. At nonnegative integer $z$ they are the actual nonnegative generalized divisor counts. The same interpolation identity holds. The evaluations are different from $P_Y(j)$ and must not be interchanged without this separate coefficient proof.

### 4.1 Why a naive analytic bound on the positive evaluations fails

For each fixed nonnegative integer $j$, the squarefree generating function extends via

$$ A_{j,y}(s)=\prod_{p>y}(1+jp^{-s})=\zeta(s)^jB_{j,y}(s), $$

$$ B_{j,y}(s)=\prod_{p\le y}(1-p^{-s})^j\prod_{p>y}(1+jp^{-s})(1-p^{-s})^j.\tag{8} $$

The correction is holomorphic on $\Re s>1/2$ for fixed $j,y$; the infinite product has absolutely summable deviations after first-order cancellation. The main pole at 1 and its order $j$ require payment. Fractional exponents are not an automatic substitute: $\zeta(s)^z$ may have branching at zeros for noninteger $z$.

Even granting a filter that exactly removes the main pole, the growing-order correction is **not** uniformly subpower. The following explicit calculation uses the actual $y\asymp T^2$, $j=D\asymp T/\log T$ and any fixed $1/2<\sigma<1$. Choose $s=\sigma+i\tau$ with $\tau\in[\pi/\log y,1.05\pi/\log y]$. For $y^{3/4}\le p\le y$, $\tau\log p\in[3\pi/4,1.05\pi]$ and $\cos(\tau\log p)$ is uniformly negative. Consequently $\log|1-p^{-s}|\ge c_\sigma p^{-\sigma}$ there, whereas the contribution of primes below $y^{3/4}$ is bounded below by $-C_\sigma y^{3(1-\sigma)/4}$. The prime number theorem on $[y/2,y]$ gives, uniformly on this short contour segment,

$$ \log\left|\prod_{p\le y}(1-p^{-s})^j\right|\ge c_\sigma j\frac{y^{1-\sigma}}{\log y}. $$

Since $j y^{-\sigma}\to0$, Taylor expansion of the second factor of (8) gives

$$ \left|\log\left|\prod_{p>y}(1+jp^{-s})(1-p^{-s})^j\right|\right|
\le C_\sigma j^2 y^{1-2\sigma}. $$

This is strictly smaller than the preceding lower bound: their ratio is $O(j y^{-\sigma}\log y)=o(1)$. The real point $\sigma$ is not a zero of zeta (use the alternating eta series), and $\tau\to0$, so $\log|\zeta(s)^j|=O_\sigma(j)$. Thus

$$ \boxed{\log|A_{D,y}(\sigma+i\tau)|\gg_\sigma \frac{T^{3-2\sigma}}{(\log T)^2}\gg T.}\tag{9} $$

The second comparison means the ratio to $T$ tends to infinity. The same lower bound applies to the generalized rough divisor generating function $Z_y(s)^D$ directly, without its squarefree correction. This is not a large but fixed constant: it depends superlinearly on the observation horizon in logarithmic scale. A Gaussian filter with variance $vT$ for fixed $v>0$ contributes an exponential with logarithm $O(T)$ on a fixed vertical line, and its imaginary-height damping here has log only $O(T/(\log y)^2)$. A fixed compact-test transform or a pole-killing polynomial factor $(s-1)^D$ is not enough to pay (9) by an absolute contour estimate. For a fixed nonzero analytic transform, any zero at $\sigma$ has finite order and costs at most a logarithmic factor along this segment.

Therefore this interpolation attempt has an actual source-matched cost obstruction: **subpower extrapolation does not imply subpower estimates of the evaluated arithmetic fields**. It remains possible that cancellations in the contour integral, combined before absolute estimation, could control the observations. No impossibility theorem for such cancellations is claimed. In particular (9) is not a lower bound for a finite sum $P_Y(j)$; it identifies why termwise absolute analytic bounds on this contour do not supply the desired theorem.

External literature was checked for short-interval estimates; e.g. [Matomäki and Radziwiłł, Multiplicative functions in short intervals, Annals of Mathematics (2016)](https://annals.math.princeton.edu/2016/183-3/p06) supplies cancellation relative to interval length in almost all intervals, not a square-root-scale power bound on these actual weighted cells. No external result of the required strength has been imported here. The exact latest literature was not exhaustively surveyed.

## 5. Final mathematical state

- **PAPER-DERIVED:** actual signed gcd-class decomposition (2), and the large-gcd saving (4) from (1). The small-gcd sector retains the bipolar rate under the inherited exact rate.
- **PAPER-DERIVED:** holomorphic positive-mask multiplier and positive leading polar coefficient (6), including arbitrary bounded/subpower nonnegative masks. No localized energy lower claimed solely from that identity.
- **PAPER-DERIVED:** exact parity interpolation (7) with subpower amplification. The full positive-evaluation estimates are not supplied.
- **FALSIFIED AS A SUFFICIENT BOUNDING STRATEGY:** treating the growing-order rough Euler multiplier as a subpower loss in termwise absolute contour estimates at fixed $1/2<\sigma<1$; the actual lower (9) rules out that assumption. This does not refute an actual signed upper or cancellation before absolute estimation.
- **OPEN:** the strict cofinal signed bound on the primitive/small-gcd balanced-product correlations, the alternative direct fixed-cutoff prefix bound, or one opposed-polarity survivor product with every remainder paid.
- **OPEN:** independent native terminal RH, C1, and all required formal qualifications.

The useful narrowed question is whether an independently proved signed estimate exists for the actual balanced-product weight $r_J(v)$ or the retained small-gcd field, with no imported attributed arithmetic upper. A positive mask does not remove its poles; an unsigned-only estimate and a termwise absolute interpolation estimate do not pay its signs. This delta does not close S5/S5.P and must not be promoted to proof authority.
