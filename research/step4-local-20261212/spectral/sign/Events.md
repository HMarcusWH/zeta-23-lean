# Sparse signs and a local test at prime events

**Scope.** The signed Encabulator ramp admits two further tests. The first uses arbitrarily slowly growing numbers of observations in a unit interval of log centers. The second uses the unsmoothed ramp and **only prime data near the chosen centers**, with no initial segment. Both give ordinary limits. Neither supplies the independent upper at unbounded indices.

## 1. Sparse observations

Use the [signed ramp](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/RAMP.md) and its normalized form
$$
 G(x)=\sum_{m\le x}\Lambda(m)(x/m-1)-x\log x+(1+\gamma_E)x,\qquad
 F(t)=e^{-t/2}G(e^t).
$$
For each distinct nontrivial zero $\rho$ put $w=\rho-1/2=\delta+i\gamma$ and $a_w=m_\rho/(\rho(1-\rho))$, where $m_\rho$ is the multiplicity. Put $\Delta=\sup\delta$. We use the [signed expansion](https://github.com/HMarcusWH/zeta-23-lean/blob/35137e965b8f463304a1c39f150bc6beeb76ab4a/research/step4-local-20261212/linkup/Cofinal.md)
$$
 F(t)=\sum_w a_w e^{wt}+O(e^{-t/2}),\qquad \sum_w|a_w|<\infty                         \tag{1}
$$
for $t\ge1$. The error is exactly $e^{-t/2}(\log(2\pi)-\sum_{j\ge1}e^{-2jt}/(2j(2j+1)))$. The sites are nonreal, locally finite and invariant under conjugation and negation.

Let $T\to\infty$ and take **any** integer $q=q(T)\to\infty$ with $q=o(\sqrt T)$. Set $v=T/q^2$, $B=2T/q$, $d=1/(10q)$. For $k=0,\ldots,10q$ compute
$$
 S_k=\frac1{\sqrt{2\pi v}}\int_{T-B}^{T+1+B}
 F(t)\exp\left(-\frac{(t-T-kd)^2}{2v}\right)dt.                         \tag{2}
$$
For any fixed integer $K$ from $1$ to $9\cdot10^{11}$ define $A_K$ as the largest $a>0$ for which $K+1$ entries in increasing order alternate in sign with magnitudes at least $a$. Set it to zero if there is no such list.

**Theorem 1.** With no assumption on attainment of $\Delta$,
$$
 \lim_{T\to\infty}\frac{\log(1+A_K)}{T}=\Delta.                       \tag{3}
$$
Under RH all entries tend uniformly to zero. If $\Delta>0$ is unattained, (3) holds for every fixed $K$. With errors of at most $1/4$ per observation, omit entries of magnitude below one and count changes in the rest. Fewer than $K$ changes along any unbounded subsequence is equivalent to RH for the displayed range of $K$.

The interval of **centers** has length one. The underlying data occupy a larger interval of length $1+4T/q=o(T)$. Sparse observations do not imply sparse prime enumeration. For example $T=(5j/2)\log 2$ places every integration inside the original power window $[2^{2j},2^{3j}]$ in the $x$ variable for all large $j$. Rational interval quadrature suffices for (2) at computable inputs. One may use the finite sum of continuous functions $(e^t/m-1)_+$ up to any explicit integer upper bound for $e^{T+1+B}$ and use Lipschitz bounds on this compact interval.

### Proof of Theorem 1

Integrate the series (1) on the full real line after removing the elementary error. Gaussian integration gives, uniformly in $k$,
$$
 S_k=\sum_{|\gamma|\le\pi q}a_w\exp(w(T+kd)+v w^2/2)+O(e^{-T/3}).    \tag{4}
$$
In fact the total cost of extending the series beyond the integration limits is at most a constant times
$$
 e^{(T+1)/2+v/8}\exp(-(B-v/2)^2/(2v))=e^{(-3/2+o(1))T}
$$
by completing the square and using the Gaussian tail bound on both sides. The elementary error costs $O(e^{-(T-B)/2})$. Frequencies above the displayed cutoff cost $O(e^{(T+1)/2+v/8-\pi^2 T/2})$. Equation (4) gives the upper rate in (3). Under RH it tends to zero by absolute summability, since $v\to\infty$ and there is no real site.

If $\Delta>0$ is attained, let $\omega$ be the least positive ordinate there. Its conjugate pair dominates (4) in units of
$$
 E_T=\exp(\Delta T+v(\Delta^2-\omega^2)/2).
$$
Indeed the finitely many sites with $|\gamma|\le\omega$ and lower displacement lose an exponential in $T$, since $v=o(T)$. Above $\omega$ use $|\delta|\le\Delta$ and dominated convergence with the factor $\exp(-v(\gamma^2-\omega^2)/2)$. The resulting leading expression divided by $E_T$ is
$$
 2|a_{\Delta+i\omega}|\,e^{\Delta kd}\cos(\omega kd+\phi_T)
$$
with a uniform $o(1)$ error. There are at least $\lfloor\omega/\pi\rfloor$ cosine extrema on a unit interval. Their nearest grid points are ordered, distinct and retain a uniform positive margin for all large $T$. [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) gives $\omega>3\cdot10^{12}$. Thus the allowed number of changes fits, with $\log E_T/T\to\Delta$.

For $0<c<\Delta$ let $\mathcal Z_c$ contain the right sites with $\delta>c$ and $\gamma>0$. By [Ingham's estimate](https://arxiv.org/pdf/2507.15184#page=1)
$$
 N_c(H)\ll_c H^{\alpha_c}\log^5 H,\qquad
 \alpha_c=\frac{3(1/2-c)}{3/2-c}<1,\qquad
 D_c=\sum_{w\in\mathcal Z_c}\frac{\pi}{\gamma}<\infty .           \tag{5}
$$
Here $N_c(H)$ counts these sites up to height $H$. If $\Delta$ is unattained then $D_c\to0$ as $c\uparrow\Delta$, by dominated convergence. Fix a length $L>0$ as small as desired. Choose $c$ arbitrarily close to $\Delta$ with $5D_c<L$. Take $w_*=\delta_*+i\gamma_*$ of smallest ordinate in $\mathcal Z_c$.

For each **other** $w\in\mathcal Z_c$ retained in (4), use the following probability on the observation grid. Put $j=\lfloor\pi/(\gamma d)\rfloor$. The chord between the points of phases $j\gamma d,(j+1)\gamma d$ intersects the negative real ray since these angles enclose $\pi$ and differ by at most $\pi/10$. Thus a probability on $0,jd,(j+1)d$ has zero integral of $e^{i\gamma u}$. Tilt its weights by $e^{-\delta u}$ and renormalize. The resulting probability annihilates both $e^{wu}$ and $e^{\bar w u}$. Its support lies in $[0,1.1\pi/\gamma]$.

Convolve these finitely many probabilities to obtain $\nu_q$, supported on grid points through $1.1D_c$. Its multiplier at $w_*$ is bounded away from zero as $q\to\infty$. To see this, for any fixed competing site let $d_w=\pi/\gamma$. Its factor tends to
$$
 \frac{e^{\delta d_w}+e^{w_*d_w}}{1+e^{\delta d_w}},
$$
because the two positive shifts coalesce at $d_w$ and their combined untilted mass tends to $1/2$. This factor cannot vanish. Vanishing would require $\delta=\delta_*$ and $\gamma_*/\gamma$ an odd integer, forcing the identical site by minimality. The remaining factors differ from one by $O_{w_*}(1/\gamma)$ uniformly, so (5) controls the tail product.

Averaging the grid values in (4) with these nonnegative weights leaves the target pair with amplitude at least $\exp(\delta_*T-o(T))$, up to a cosine, and an error $O(e^{cT+o(T)})$. Here the amplitude loss at the fixed target is $O_{w_*}(v)$ in the logarithm. In each subinterval of length $L$ one can place grid points near both cosine extrema with all shifts still inside the subinterval. Indeed $2\pi/\gamma_*\le2D_c$ and the support costs at most $1.1D_c$. Positivity gives original observations of both signs at the stated margin in that subinterval. Choose $K+1$ disjoint such intervals in the unit interval and select alternating signs. Letting $c\uparrow\Delta$ proves (3). The argument uses no lower bound for spacing between competing zeros. When $\Delta>0$, any bounded errors preserve the chosen signs, and under RH errors at most $1/4$ eventually leave no retained entries. This proves the final assertion.

### A spectral version and the role of the sample count

Exactly the same proof works with (1) on the same distinct centered nontrivial zeta sites, retaining their symmetries, the finite-height theorem and (5). The coefficients may be replaced by any absolutely summable family with conjugate values on conjugate sites and nonzero values on every site with positive real part. The elementary remainder may be zero or any real function of order $O(e^{-t/2})$ for $t\ge1$. In particular use the compact mixed Weil pairing
$$
 W(\tau_tg,g)=\sum_w m_\rho\widehat g(w)\widehat g(-w)e^{wt}
$$
for a fixed smooth real pole-neutral $g$ visible at all off-axis sites, as in [Cofinal §4](https://github.com/HMarcusWH/zeta-23-lean/blob/35137e965b8f463304a1c39f150bc6beeb76ab4a/research/step4-local-20261212/linkup/Cofinal.md). Each observation is then a single pairing of $g$ with a positive average of translates of $g$ of norm at most $\|g\|_2$. The required upper on the number of alternations still has to be proved from the actual form.

There is an obstruction to replacing the grid by a bounded number of centers in any argument using just these spectral hypotheses. Suppose at most $M$ centers $T+u_j(T)$ are chosen in the unit interval along an unbounded sequence, independently of the spectrum. Pass to a subsequence on which the ordered offsets tend to fixed $u_j$ and the number is fixed and positive. One can choose an arbitrarily high fixed frequency $\omega$ making every $\omega(u_j-u_1)$ within $1/10$ of a multiple of $2\pi$. This follows by simultaneous pigeonhole approximation of the finitely many differences with $\omega=2\pi m$. Either the approximating integers are unbounded or a common exact period gives arbitrarily large multiples. Add a conjugation- and negation-symmetric quartet at $\pm\delta\pm i\omega$ with $0<\delta<1/2$ to a line-only spectrum. Along a further subsequence the common phase $\omega(T+u_1)+v\delta\omega$ converges modulo $2\pi$. Choose the phase of the fixed right coefficient to cancel its limit. Give the opposite site the same coefficient and the conjugate sites conjugate coefficients. All the observations are then eventually positive along this subsequence, despite exponential growth. The construction permits general nonzero coefficients. It changes the spectrum and does not assert such aliasing for the arithmetic zeta coefficients.

## 2. A test using only nearby prime events

Set $X=2^n$, $T=\log X$, $k=\lceil\sqrt n\rceil$, $h=2^{-k}$ and $b=1+\lfloor\log_2 n\rfloor$. Use the prime centers
$$
 \mathcal P_n=\{p\text{ prime}: X\le p\le X(1+1/b)\}.
$$
For real $x$ in this interval put
$$
 \begin{split}
 D_h(x)&=\sum_{m\ge2}\frac{\Lambda(m)}{m}[xh-|m-x|]_+
    -x\big((1+h)\log(1+h)+(1-h)\log(1-h)\big),\\
 Y_h(x)&=\frac{|D_h(x)|}{h\sqrt{x}}.
 \end{split}                                                     \tag{6}
$$
The main term is the integral of the same triangle against $du/u$. There is no Euler constant. All prime powers used lie between $X(1-h)$ and $X(1+1/b)(1+h)$.

**Theorem 2.** For every fixed $r>0$,
$$
 \lim_{n\to\infty}
 \frac1T\log\left(1+\frac1{|\mathcal P_n|}\sum_{p\in\mathcal P_n}Y_h(p)^r\right)
   =r\Delta,\qquad
 \lim_{n\to\infty}\frac1T\log\left(1+\max_{p\in\mathcal P_n}Y_h(p)\right)=\Delta. \tag{7}
$$
The center sets are nonempty eventually. Under RH, $Y_h(x)\le8+4k$ uniformly for every sufficiently large $n$. Thus the upper $(8+4k)^r$ on any one of these means at arbitrarily large indices suffices for RH. If $\Delta>0$ then for every $0<\beta<\Delta$ at least $X^{1-o(1)}$ of the prime centers satisfy $Y_h(p)>X^\beta$ at **every** large index. This count allows the proportion to tend to zero.

### Removing the prefix and bounding the line contribution

An exact second difference gives
$$
 D_h(x)=G(x(1+h))+G(x(1-h))-2G(x).
$$
Indeed the linear terms cancel, including the contribution of every event below the support. Write $V_h(t)=e^{-t/2}D_h(e^t)$. By (1),
$$
 V_h(t)=\sum_w a_w K_h(\rho)e^{wt}+O(e^{-t/2}),\qquad
 K_h(s)=(1+h)^s+(1-h)^s-2 .                                      \tag{8}
$$
The error is uniform for $0<h\le1/2$. Concavity of $x^{\Re\rho}$ gives $|K_h(\rho)|\le4$. At each fixed site $a_w K_h(\rho)=-m_\rho h^2(1+O_w(h^2))$. In particular no fixed site is lost as $h\to0$. The upper rates in (7) follow since $\log(1/h)=o(T)$.

Under RH put $U=1/h$. The integral second-difference formula and $(1-h)^{-3/2}<3$ give
$$
 \frac{|K_h(\rho)|}{|\rho(1-\rho)|}
 \le \min(3/U^2,4/\gamma^2)\le\frac{7}{U^2+\gamma^2}.
$$
For $s=1/2+U$, $U\ge2$, the paired product of $\xi$ and its explicit gamma factor give
$$
 U\sum_w\frac{m_\rho}{U^2+\gamma^2}
 =\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi
  +\frac12\psi(s/2)+\frac{\zeta'}{\zeta}(s)\le1+\frac12\log U .
$$
Here $\psi(a)\le\log a$ follows from Jensen's inequality for the log of a Gamma random variable of shape $a$ and unit scale. The Euler product gives $\zeta'/\zeta(s)<0$. Together these bounds give $Y_h(x)\le7(1+\frac12\log U)+o(1)<8+4k$.

### Isolating one site on a shrinking interval

Assume $\Delta>0$ and fix $0<c<\delta_*=\Re w_*$ for a chosen right site with positive ordinate. Let $L=\log(1+1/b)$. For each $n$ we construct a complex measure $\mu_n$ supported on $[0,L/2]$ with total variation at most one, annihilating the exponentials from all other sites with $\delta>c$, including the conjugate of $w_*$. Its transform at $w_*$ will be at least $\exp(-o(T))$ in modulus.

Choose $\alpha_c<a<1$ in (5), and then an integer $A$ with $A(1-a)>1$. Put $H=(\log T)^A$. For all sufficiently large $n$ we have $H>2|w_*|$ and, by dyadic summation,
$$
 \sum_{w\in\mathcal Z_c,\ \gamma>H}\frac{\pi}{\gamma}
 \ll_c H^{a-1}=o(L).
$$
For each such site convolve the probability on $0,d_w=\pi/\gamma$ with respective masses proportional to $e^{\delta d_w},1$. This kills the site and its conjugate. The infinite convolution exists by taking the sum of independent shifts bounded by the displayed convergent sum. Its support lies in $[0,L/4]$ and its transform at $w_*$ is $1+o(1)$ by the support bound.

There are $m=O_c(H^a)$ remaining sites to kill, including negative ordinates and omitting $w_*$. For each such $w$ use a measure
$$
 \frac{\delta_s-e^{ws}\delta_0}{1+|e^{ws}|},\qquad
 s=\frac{L}{100(m+1)(H+1)},
$$
with subscripts denoting point masses. The total support cost is at most $L/4$. Each measure has total variation at most one. At $w_*$ its transform has modulus at least $C_*s$ for some fixed $C_*>0$. In fact $|(w_*-w)s|<1/2$, so $|e^{(w_*-w)s}-1|\ge |w_*-w|s/2$ by the series, and local finiteness separates the fixed target from all other sites. The product loss in the logarithm is $O_*(m\log(2/s))=o(T)$. Convolution of all the measures gives the stated $\mu_n$.

Apply $\mu_n$ to $V_h(T+u)$ in (8). Absolute summability controls the discarded sites with $\delta\le c$ by $O(e^{cT})$. The single surviving term has magnitude at least $e^{\delta_*T-o(T)}$, since $\log h^{-2}=o(T)$. Hence for some $t_0\in[T,T+L/2]$,
$$
                         |V_h(t_0)|\ge e^{\delta_*T-o(T)}.          \tag{9}
$$
The shrinking support is important. A convolution sized for one fixed $c$ on a fixed interval need not fit these windows.

### Passage to many prime centers

For $t\in[T,T+L/2]$, $0\le u\le L/2$, (8) gives the uniform bound
$$
 |V_h(t+u)-V_h(t)|\ll e^{\Delta T}\sqrt u+e^{-T/2}.
$$
Indeed $|e^{wu}-1|\ll\sqrt{|w|u}$ and $\sum_w |a_w|\sqrt{|w|}<\infty$ by the classical zero count $N(R)=O(R\log R)$. Fix any $0<\eta<1/4$ and choose $\delta_*>\Delta-\eta/4$. The whole interval $[t_0,t_0+e^{-\eta T}]$ therefore retains at least half the lower bound (9) for large $T$.

The corresponding $x$ interval has length comparable to $X^{1-\eta}$. Huxley's prime number theorem for short intervals, as stated by [Matomäki and Teräväinen, JEMS 25 (2023), equation (1.1)](https://www.utupub.fi/bitstream/handle/10024/183097/4411198-10.4171-jems-1205-print.pdf?isAllowed=y&sequence=1#page=1), gives $\gg X^{1-\eta}/\log X$ prime centers there. Higher powers cost $O(\sqrt X\log^2 X)$ in the von Mangoldt sum. Since $|\mathcal P_n|\le 2X$, the lower rate of the mean is at least $r\delta_*-\eta$. Taking $\eta\downarrow0$ proves both limits and the count. The choice of $\delta_*$ is fixed before $n\to\infty$ for each $\eta$. No rate of approach of individual zeros to $\Delta$ is needed.

This argument also works for any $h\to0$ with $\log(1/h)=o(T)$ and any log length $L\to0$ with $\log(1/L)=o(\log T)$. In the isolation step take $H=L^{-A}$, so $m=T^{o(1)}$ and the total logarithmic loss remains $o(T)$. The displayed bound under RH then uses $k=\lceil\log_2(1/h)\rceil$.

## 3. What changing the samples cannot do

Choosing a pair **inside one prime-power gap**, with the triangle wholly in the gap, suppresses the signal unconditionally. When $(x(1-h),x(1+h))$ contains no prime power, (6) gives
$$
 Y_h(x)=\frac{\sqrt x}{h}\big((1+h)\log(1+h)+(1-h)\log(1-h)\big)
 \asymp h\sqrt x
$$
for $h\le1/2$, by the second derivative $2/(1-h^2)$ of the expression in parentheses. In particular every interval with $xh$ bounded has a vanishing empty-cell signal. Even allowing events, the trivial bound $\Lambda(m)\le\log m$ yields
$$
 Y_h(x)\ll (xh+1)\frac{\log(2x)}{\sqrt x}
$$
for all real centers. Hence every choice $h\le x^{-1/2}$ gives at most logarithmic growth unconditionally. This cannot be substituted into (7) to force a zero-free half-plane. The fixed-site term after normalization by $h$ already loses a factor of order $h$, which is exponentially small in $T$ on those scales.

## 4. A one-sided test and rapid alternation at actual prime events

The preceding shrinking-interval theorem uses absolute values. We can retain **only positive excess** by taking intervals of log length tending to infinity as slowly as desired. Keep $X,T,h,k$ as in §2 and take any $L_n\to\infty$ with $L_n=o(T)$. Let $\mathcal Q_n$ consist of the primes in $[X,Xe^{L_n}]$. Write $Z_h(x)=D_h(x)/(h\sqrt x)$, with its sign. The same $h$ is used throughout the interval.

**Theorem 3.** For either choice of sign and any fixed $r>0$,
$$
 \lim_{n\to\infty}\frac1T
 \log\left(1+\frac1{|\mathcal Q_n|}\sum_{p\in\mathcal Q_n}
           [\pm Z_h(p)]_+^r\right)=r\Delta .                         \tag{10}
$$
Under RH the prime list has no entries with $|Z_h|>8+4k$ eventually. If $\Delta>0$, fix $0<\beta<\Delta$ and count sign changes in increasing prime order, retaining only entries of magnitude above $X^\beta$. The lower limit of this count divided by $L_n$ is at least $\omega/\pi>9\cdot10^{11}$ if the supremum is attained, with $\omega$ as in §1. It is infinite otherwise. Consequently, even a bound of $9\cdot10^{11}L_n$ changes **after omitting entries of magnitude at most $8+4k$** on an unbounded sequence suffices. Inserting additional entries before counting cannot decrease the number of changes.

### Extremal displacement attained

Use the primitive argument from the fixed-ramp sign test, now with varying coefficients. For integer $j\ge2$ set
$$
 P_{j,n}(t)=\sum_w \frac{a_w K_h(\rho)}{h^2(w-\Delta)^j}e^{(w-\Delta)t}.
$$
At each fixed $n$ its $j$th derivative is the spectral part of $e^{-\Delta t}V_h(t)/h^2$ by absolute convergence. The integral second-difference bound for $0\le\Re\rho\le1$ gives $|a_wK_h(\rho)|/h^2\le4m_\rho$. Since $\sum m_\rho/\gamma^2<\infty$, dominated convergence gives
$$
 P_{j,n}(t)=-\sum_{\Re w=\Delta}\frac{m_\rho}{(i\gamma)^j}e^{i\gamma t}+o(1)
$$
uniformly on $t\ge T$. The leading pair at $\pm\omega$ dominates the remaining terms with a strict positive margin for sufficiently large fixed $j$. Indeed the scaled tail after multiplication by $\omega^j$ tends to zero by the same summability.

On every fixed block of length $B_0$ the extrema of that pair supply at least $\lfloor\omega B_0/\pi\rfloor$ points of alternating sign with a fixed positive margin, uniformly for large $n$. The mean-value theorem $j$ times loses $j$ points and multiplies the margin by at least $(2/B_0)^j$. The elementary error in (8) divided by $h^2 e^{\Delta t}$ is negligible. Thus the original $Z_h(e^t)$ has these alternating signs with magnitudes $\gg_{B_0}h e^{\Delta T}$.

### Extremal displacement unattained

Take $c>\beta$ arbitrarily close to $\Delta$ in (5) with $3D_c<B_0$. As in §1 choose $w_*$ of smallest ordinate in $\mathcal Z_c$. Convolve the exact two-point probabilities of §2 on $0,\pi/\gamma$ for all other members of $\mathcal Z_c$. This positive measure has support in $[0,D_c]$ and nonzero transform at $w_*$ by the product argument in §1. Applied to (8), it leaves a conjugate pair with amplitude $\gg h^2 e^{\delta_* t}$ and error $O(e^{ct})$. The phase can vary with $n$. Each length-$B_0$ block contains a full period with space left for every shift. Positivity supplies both signs of $Z_h(e^t)$ of magnitude $\gg h e^{\delta_* T}$ in every block. The length $B_0$ can be arbitrarily small.

### Rounding and the one-sided means

For $t\in[T,T+L_n]$ the modulus estimate from §2 holds with $e^{\Delta T}$ replaced by $e^{\Delta T+o(T)}$. For each $0<\eta<1/4$ take $\delta_*>\max(\beta,\Delta-\eta/4)$ in the unattained case. Each witness survives on a one-sided neighborhood of log length $e^{-\eta T}$ inside its block, with at least half the lower margin for all large $n$. For the sign count one may trim a block endpoint by $e^{-\eta T}$ if necessary, or select a prime in the open block on whichever side of the witness fits. Opposite-sign neighborhoods cannot overlap. Huxley's result gives at least $X^{1-\eta-o(1)}$ prime centers per neighborhood. Since $|\mathcal Q_n|\le X^{1+o(1)}$, the lower rate for either mean is at least $r(\Delta-\eta/4)-\eta$ using one block containing both signs. The upper rate follows from (8). Letting $\eta\downarrow0$ proves (10).

Tile the interval by fixed blocks, ignoring the final partial one. The internal changes add. In the attained case the lower density is at least $(\lfloor\omega B_0/\pi\rfloor-j-1)/B_0$ for all sufficiently large fixed $B_0$. In the unattained case it is at least $1/B_0$ for all sufficiently small fixed $B_0$. Taking the corresponding limits proves the count. The RH bound on the longer interval follows from the same uniform estimate as in §2.

This test uses the sign of a local excess of prime mass over a smooth integral. An upper on just the positive excess is sufficient. The unconditional estimate for tiny gaps in §3 does not extend to the stated width.

## 5. Exact Encabulator replay

Run **python -B checks.py --analysis /path/to/companions/discovery/analysis** against the [pinned ramp source](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/ramp.py). The [companion](checks.py) checks the source digest, independently sieves through $2^{17}$, compares the full prime-power list, and uses the source's logarithm and Euler-constant enclosures on its $2^{-136}$ grid. Every local triangle is evaluated directly and compared for overlap with a full three-point ramp difference including the earlier events. Squaring before division avoids rounding square roots. The source's public validator remains limited to its original window and goals. This replay uses its arithmetic routines.

All **2,857 prime centers** across the 13 windows $4\le n\le16$ passed the overlap and finite upper checks. The maximizer in each row is unique by disjoint interval comparison. Selected rows give the following outward enclosures.

| $n$ | Prime centers | Maximizing prime | Maximum of $Y_h^2$ | Mean of $Y_h^2$ |
|---:|---:|---:|---|---|
| 4 | 2 | 17 | $[.028251352599,.028251352600]$ | $[.026624311991,.026624311992]$ |
| 8 | 12 | 317 | $[.073012310163,.073012310164]$ | $[.041785239803,.041785239804]$ |
| 12 | 121 | 4373 | $[.033966377867,.033966377868]$ | $[.009671652303,.009671652304]$ |
| 16 | 1174 | 71867 | $[.027124524006,.027124524007]$ | $[.012638084345,.012638084346]$ |

These are checks of §2 only. The sparse Gaussian observations and the long-interval sign test were not run. The analytic proofs and the independent unbounded estimate are outside the executable checks.

## 6. A comparison with distinct bases surviving almost all trial divisions

The following obstruction concerns proofs using weakened information about the prime weights. It changes exact primality and the completion. For every $0<d<1/10$ one can replace the primes by a set of distinct integer bases $\mathcal B$ with these properties.

* Any prescribed initial segment of the primes is unchanged. Up to $X$ the symmetric difference has size $O(X^{1/2+d}/\log X)$.
* Every selected large base $r$ has no prime divisor at or below $\sqrt r-4r^{3/10}$. Different bases have disjoint lists of powers. The Euler product $\prod_{r\in\mathcal B}(1-r^{-s})^{-1}$ has nonnegative integer coefficients.
* With $\Lambda_{\mathcal B}(r^k)=\log r$ and zero elsewhere, the prime number theorem on Huxley's intervals persists. The limits (7) and (10), using these weights and still sampling at ordinary prime centers, hold with $\max(\Delta,d)$ in place of $\Delta$. In particular both upper tests fail.
* An altered even entire completion has positive theta density and agrees with the original zero multiset through any prescribed height.

**Construction.** Use the quartet $\mathcal W=\{\pm d\pm i\Gamma\}$ with $\Gamma$ sufficiently large and different from all actual zero ordinates. Put $b_0(y)=-\sum_{w\in\mathcal W}y^{w-1/2}$. Start at a fixed sufficiently large $Y_0$ and use consecutive intervals $(v,v+v^{4/5}]$. For positive correction there are many available semiprimes $r=ab$ with primes
$$
 \sqrt v-2v^{3/10}<a\le\sqrt v-v^{3/10},\qquad
 v/a<b\le(v+v^{4/5})/a .
$$
Huxley's theorem applies twice since these lengths are comparable to the $0.6$ power of their starting scales. There are $\gg v^{3/10}/\log v$ choices of $a$ and as many choices of $b$ for each $a$. They give distinct products since $a<\sqrt v<b$. Also $\sqrt r-a\le 3v^{3/10}$. For negative correction one may remove ordinary primes from the interval. The available log mass in either direction exceeds any fixed multiple of $v^{3/10+d}$ eventually.

In each interval match the integral of $b_0$ minus the accumulated signed base log error at the left endpoint. Add semiprimes or remove primes, stopping as soon as the requested absolute mass is reached. The endpoint error is at most the last log weight, so induction gives $O(\log v)$ there. The requested mass is $O(v^{3/10+d})$. This also bounds the error inside the interval. The added bases are squarefree products of two distinct primes, so uniqueness of ordinary prime factorization prevents all power collisions with other bases. Unique representation by arbitrary products of selected bases is **not** claimed.

Summing the absolute cost over $O(V^{1/5})$ intervals in each dyadic block of scale $V$ gives total changed log mass $O(X^{1/2+d})$ through $X$. Splitting at $\sqrt X$ gives the count above. The total change at higher powers is $O(X^{1/4+d/2}\log X)$. Hence, with $\kappa=3/10+d<1/2-d$,
$$
 E(x)=\sum_{m\le x}(\Lambda_{\mathcal B}(m)-\Lambda(m))
               -\int_{Y_0}^x b_0(y)\,dy=O(x^\kappa)\qquad(x\ge Y_0).
$$
On intervals of length $H\le x$ this changes the von Mangoldt sum by $O(Hx^{-1/2+d}+x^\kappa)$, proving the short-interval assertion.

**The local test.** Integrate the difference of the weights against $[xh-|y-x|]_+/y$. This continuous triangle divided by $y$ rises from zero to $h$ and falls to zero, so integration by parts charges at most $O(hx^\kappa)$ for $dE$. For each quartet site put $\rho=1/2+w$. The remaining integral is the second difference of $-y^\rho/(\rho(\rho-1))$ because its second derivative is $-y^{\rho-2}$. Thus the altered (8) adds exactly
$$
 \sum_{w\in\mathcal W}\frac{K_h(1/2+w)}{1/4-w^2}e^{wt}
       +O(h e^{(\kappa-1/2)t}).
$$
All density, summability and isolation arguments in §§2 and 4 survive four extra sites. In the primitive argument one takes primitives of the spectral series alone, absorbing the new error after differentiating as before. The error remains exponentially small even after division by $h^2$. This proves the claimed limits regardless of the location of the original zeros.

**The completion.** Write $Q(z)=\prod_{w\in\mathcal W}(z-w)$ and $L_{\mathcal B}$ for the Euler product. As in the [earlier comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/35137e965b8f463304a1c39f150bc6beeb76ab4a/research/step4-local-20261212/local/proofs/Insufficiency.md), on $\Re s>1$ one has
$$
 -(\log (L_{\mathcal B}/\zeta))'(s)=
 -\sum_{w\in\mathcal W}\frac{Y_0^{-(s-1/2-w)}}{s-1/2-w}
 +\int_{Y_0}^{\infty}y^{-s}\,dE(y).
$$
The integral continues holomorphically to $\Re s>\kappa$ by partial summation. Adding $Q'(s-1/2)/Q(s-1/2)$ removes the poles. A primitive with the appropriate sign and constant gives $L_{\mathcal B}(s)=\zeta(s)Q(s-1/2)e^{V(s)}$ by continuation, with $V$ holomorphic there. Inserting the extra factor $e^{-V(s)}$ into the usual completion gives $\xi(s)Q(s-1/2)$. In centered coordinates its density is
$$
 \Phi^{(4)}+2(\Gamma^2-d^2)\Phi''+(\Gamma^2+d^2)^2\Phi
$$
for the original positive even theta density $\Phi$. Both derivative ratios $\Phi^{(j)}/\Phi$, $j=2,4$, are bounded below by the theta tail and continuity, as in §1 of the cited comparison. The displayed density is therefore positive for sufficiently large $\Gamma$. This example leaves exact recognition of the last possible prime factors and the standard completion available to an argument about zeta.
