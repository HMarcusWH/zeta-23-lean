# Detecting signed zeros on a short arithmetic grid

**A common argument for R001 and the S1/S2 prime discrepancy**

A positive three-point average on an equally spaced grid can remove a prescribed conjugate pair of exponentials exactly. Centering the shifts makes the loss at a fixed surviving frequency quadratic in the shift length. This permits many such averages while keeping the total response away from zero. The test itself uses no zero data.

## 1. Sampling lemma

Suppose, for $t\ge1$, that a real function has the expansion
$$
 f(t)=O((1+t)^C e^{bt})+\sum_z c_z e^{zt},
$$
where $b\ge0$, we index only nonzero coefficients, the distinct sites satisfy $b<\Re z\le1$, and the nonzero coefficients have conjugate symmetry. Assume local finiteness, $O(\log(2+n))$ sites per unit absolute-ordinate band $[n,n+1)$, and $|c_z|\ll \exp(-c\sqrt{|\Im z|})$ for some $c>0$. The coefficient at each real site is positive. Write
$$
 \Omega=\sup(\{b\}\cup\{\Re z\}),\quad
 h=T^{-3},\quad W=(\log T)^3,\quad
 \mathcal G_T=\{T+jh:0\le j\le\lfloor W/h\rfloor,\ j\in\mathbb Z\}.
$$
Then
$$
 \lim_{T\to\infty}\frac1T\log\left(e^{bT}+\max_{t\in\mathcal G_T}f(t)_+\right)=\Omega. \tag{1}
$$
With no real sites the same assertion holds with $-f$. If there are sites and $\Omega>b$, the baseline $e^{bT}$ can be replaced by 1. The endpoint test is stronger than the root limit. Absence of sites is equivalent to a bound $f(t)\le C'(1+t)^C e^{bt}$ on every grid point for arbitrarily late $T$, with a fixed constant.

*Proof.* The upper bound follows from absolute summability and $W=o(T)$. Suppose there is a site $z_*$, chosen once with real part $\sigma_*>b$. Keep its conjugate too. Discard ordinates above $H=T^2\log T$ in absolute value. Their total contribution is $O(\exp(T+W-c'\sqrt H))=o(1)$ everywhere on the grid, by the band count and summing the exponential tail. Only the proof truncates. No truncation of the observed function is needed.

For each **other** conjugate pair $z=\delta+i\gamma$, $\gamma>0$, among the retained sites, choose an integer multiple $v$ of $h$ with $\gamma v\in[2\pi/3,5\pi/6]$. This is possible uniformly because $hH\to0$. Use the positive measure of total mass one on $-v,0,v$ with weights proportional to
$$
 e^{\delta v},\qquad -2\cos(\gamma v),\qquad e^{-\delta v}.
$$
Its transform at $w$ is
$$
 P_z(w)=
 \frac{\cosh((w-\delta)v)-\cos(\gamma v)}{\cosh(\delta v)-\cos(\gamma v)}.
$$
This kills $z,\bar z$. For the finitely many low pairs choose a fixed interior angle for each and approximate it by these mesh shifts. Avoid the finitely many forbidden angles where $P_z(z_*)=0$. Such zeros would require $\Re z_*=\delta$ and $\Im z_* v=\pm\gamma v+2\pi n$. The equality cannot hold identically because the target pair was omitted. For the high pairs $|1-P_z(z_*)|\ll_{z_*} v^2$, uniformly in the chosen angle. Their total squared lengths converge by the unit-band bound. Take the low cutoff high enough that each high deviation is at most $1/2$. The product of the moduli at $z_*$ is therefore bounded below by a strictly positive constant independent of all sufficiently large $T$, using $\log(1-u)\ge-2u$ for $0\le u\le1/2$.

Convolve the probabilities. The sum of their radii is $O(\log^2(2+H))=o(W)$, since $v\ll1/\gamma$. Their combined support is still in the same mesh relative to zero. A center in the middle half of the grid interval leaves room for the entire support. All real sites remain positive under averaging. For a real target its contribution is at least $c_*e^{\sigma_* T}$, since the factors have positive real value there. For a nonreal target, the two surviving conjugate terms give twice the real part of a nonzero complex exponential with amplitude at least $c_*e^{\sigma_* T}$. The available interval of centers eventually contains several periods and the spacing tends to zero. A mesh center can thus be chosen with cosine at least $1/2$. The averaged remainder is $O((1+T+W)^C e^{b(T+W)})=o(e^{\sigma_*T})$. Some actual grid value is at least the positive average. Take a lower limit first, then the supremum over fixed targets. This proves (1).

The lemma requires no zero spacing, zero simplicity, or attained right edge. If the reciprocal absolute ordinates of the nonreal sites are summable, the proof uses a bounded convolution radius and needs only a width tending to infinity. The explicit width above avoids that extra hypothesis.

## 2. A fixed smoothing with rapid decay and no off-line blind spots

Let $s_0=1/4096$, $a_n=s_0/[n(n+1)]$, and let $\psi$ be the probability density of the sum of independent variables uniform on $[-a_n,a_n]$. The sum converges absolutely and has support in $[-s_0,s_0]$. Its bilateral moment is
$$
 B(w)=\int\psi(u)e^{wu}du=\prod_{n\ge1}\frac{\sinh(a_n w)}{a_n w}.
$$
The product follows by finite convolution and bounded convergence. At a fixed $w$ the deviations from 1 are summable, and if $\Re w\ne0$ no factor vanishes. For $|\Re w|\le1$, a factor has modulus at most $e^{a_n}$, and at most $e^{a_n}/(a_n|\Im w|)$ for nonzero ordinate. At least $c_0\sqrt{|\Im w|}$ first factors have $a_n|\Im w|\ge2$ for a fixed sufficiently small $c_0>0$ and all large ordinates. This proves $|B(w)|\ll e^{-c\sqrt{|\Im w|}}$. Fourier inversion gives a smooth density since every polynomial times the Fourier transform is integrable. This is the box convolution used by the [native sinc detector](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/UniversalSincDetector.lean). The argument also permits replacing the integral evaluations below by approximations with a certified pointwise error $O(e^{bt})$.

## 3. A finite, one-sided sum over nearby inert primes

Keep the notation $A=1/3840$, $\mathcal P_d$, $R_d$ and $Z_d(b)$ of S12. Define the nonnegative weight
$$
 w(v)=
 \begin{cases}
  2-2/v,&1\le v\le2,\\
  4/v-1,&2<v\le4,\\
  0,&\text{otherwise}.
 \end{cases}
$$
With no unknown centering term, form the real prime discrepancy
$$
 D_d(t)=2A\log 2\,e^t B(1)
 -2\sum_{p\in\mathcal P_d}\log p\int_{-s_0}^{s_0}\psi(u) w(p e^{-t-u})du . \tag{2}
$$
The sum uses only $e^{t-s_0}\le p\le4 e^{t+s_0}$. Its prime weights are fixed, nonnegative and independent of $d$ except for membership in $\mathcal P_d$.

**Theorem.** Fix $1/2<b<1$ and assume $U(\rho)-V_d(\rho)\ge0$ at the real sites $\rho>b$. Then
$$
 \boxed{Z_d(b)\ \Longleftrightarrow\
 \exists C_d>0\ \ \forall B_0\ \ \exists T\ge\max(2,B_0)\
 \ \forall t\in\mathcal G_T,\quad D_d(t)\le C_d e^{bt}.} \tag{3}
$$
In (1) with $f=D_d$ the limit is $\max(b,\Theta_d)$. Only $1+\lfloor T^3(\log T)^3\rfloor$ time samples are required per grid. Each prime sum still has exponentially large reach.

*Proof.* Put $P(x)=xR_d(x)$. Directly from the finite ramp,
$$
 -P(4x)+3P(2x)-2P(x)
 =2A x\log 2-\sum_n\lambda(n)w(n/x).
$$
For $n\le x$ both the slope and the constant cancel. On the next two intervals the coefficients are $2x/n-2$ and $1-4x/n$, respectively. The centering term cancels, including at the endpoints. Replacing $\lambda$ by primes alone changes this by $O_d(x^{1/3}\log^2(2x))$. Indeed all unramified even powers vanish, the ramified prime contributes at most $O_d(\log x)$, and there are at most $O(x^{1/3}\log x)$ remaining higher powers, each costing $O(\log x)$.

Apply (3) of S12 to this linear combination at $x=e^{t+u}$ and integrate against $\psi$. The result agrees with (2) up to the displayed higher-power error. At each signed site the new coefficient is
$$
 r_\rho\,[-(2^\rho-1)(2^\rho-2)]\, B(\rho).
$$
Neither factor multiplying $r_\rho$ vanishes for $0<\Re\rho<1$, and both are positive for real $\rho$ in that range. The elementary term costs $O_d(1+t)$, and the total from sites at or left of $b$ is $O_d(e^{bt})$ by absolute convergence. The remaining coefficients have the required decay by §2 and the unit-band bound. Thus §1 with $C=0$ proves the theorem.

**Optional finite evaluation.** The integral in (2) may be replaced by the corresponding expectation over only the first $N$ boxes. Couple it to the full random sum. The displacement is at most $s_0/(N+1)$, and $w(e^v)$ is globally Lipschitz with constant 2. Including the elementary term, the total discrepancy is $O((1+t)e^t/(N+1))$ by the trivial prime count. One can thus take $N=\lceil(1+t)e^{(1-b)t}\rceil$. This is only a finiteness assertion. No efficient computation is implied.

By S12 §6, using (3) for rich populations at tolerances decreasing to zero would give S1 and the balanced population. With a fixed margin below each requested $\beta$ and the appropriate twist avoidance it would give selected S2. Establishing these lower bounds for the inert prime sums is still open.

## 4. The actual scalar exponential-growth problem R001

Take the real smooth compactly supported test $k=(\partial_u^2-1/4)^2\psi$. It kills both pole terms by integration by parts. With $w=\rho-1/2$, its transform at $\gamma(\rho)=w/i$ is $(w^2-1/4)^2 B(w)$, nonzero whenever $0<\Re w<1/2$. Thus the [actual translated Weil expression](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/ArithmeticReduction.lean) at aperture $t/2$ is
$$
 Q(t)=\mathrm{literatureRHS}(\mathrm{translateRight}(k,t))
     =\sum_\rho m(\rho)(w^2-1/4)^2 B(w)e^{wt}.
$$
The equality uses the [Weil filter bridge](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/WeilFilter.lean) with the full arithmetic side, including archimedean terms. The series is real. Terms with $\Re w\le0$ are bounded in aggregate, and zeta has no real zero in the open strip by the alternating eta series. Polynomial factors and multiplicity preserve the required exponential decay with a smaller positive constant. Hence §1 with $b=0$ yields for **each** $\sigma=\pm1$,
$$
 \lim_{T\to\infty}\frac{\log(1+\max_{t\in\mathcal G_T}[\sigma Q(t)]_+)}{T}
 =\sup_\rho|\Re\rho-1/2|=a .
$$
A bounded positive part on arbitrarily late such grids for either one fixed sign and this one prescribed test suffices to give $a=0$. Conversely if $a=0$, absolute summability gives a bounded family for every admissible test by the existing critical-line implication. This gives an equivalent, sparser test of R001. It supplies no independent upper on the arithmetic values of $Q$.

## 5. Nearly linear sample count with another fixed test

For the prime statistic and the scalar R001 target one can choose a different fixed box convolution. Keep $\psi$ of §2 when the particular native sinc test itself is prescribed. For the new test take
$$
 a_n=\frac{s_0}{4n\log^2(2n)},\quad
 H=T(\log T)^3,\quad h=\frac1{4H},\quad W=(\log T)^3 .
$$
The sum of the widths is at most $(s_0/4)(1/\log^2 2+1/\log 2)<s_0$ by integral comparison. For $G=|\Im w|$ large, every index through $s_0G/(8\log^2(2G))$ has $a_nG\ge2$. The transform therefore has bound $O(\exp(-cG/\log^2(2G)))$ for $|\Re w|\le1$. The sum of this bound times any fixed polynomial over unit bands past $H$ is $O(\exp(-c'H/\log^2(2H)))$. To see this, split the exponential in half, use monotonicity on one factor and sum the other factor to infinity. Thus the discarded contribution in §1 is still $o(1)$ even after multiplication by $e^{T+W}$.

For the retained sites $\gamma h\le1/4<\pi/6$, so the required mesh angles still exist. At each fixed low site the angular mesh tends to zero. The radius and nonvanishing estimates are unchanged. Consequently both (3) and the two signed R001 limits hold with this new test and with only $1+\lfloor4T(\log T)^6\rfloor$ time samples. This version uses the full convolution. The stated truncation order of §3 was for the original widths. The sample count measures times, not prime operations or the cost of evaluating the smoothing.

## 6. The prescribed cubic-root Schur nodes on much shorter blocks

The equal-step grid can also be used inside a proof about the **original** nodes $u_j=j^{1/3}$ without changing a single node of the arithmetic test. Fix the phase $\sigma$ before taking limits. Use exactly the notation and input estimates in Schur §4. Let $V(T)$ be any positive function tending to infinity with $V(T)=o(T)$. Then for either fixed sign $\tau=\pm1$,
$$
 \boxed{\lim_{T\to\infty}
 \max_{T\le u_j\le T+V(T)}
 \frac{\log(1+[\tau Q_\sigma(u_j)]_+)}{u_j}=\Theta .} \tag{4}
$$
In particular the relative blocks in the Schur loss criterion (8) can be replaced by $[T,T+V(T)]$, even for $V(T)=\log\log T$. This uses the same scan, forcing and predecessor as the original signed-loss calculation. The grid for (4) has no adjustable phase or origin.

*Proof.* The upper bound and the case $\Theta=0$ follow from absolute summability and the padded error bound. Suppose $\Theta>0$. Use the positive kernel $\psi$ of §2 here and define the smooth function
$$
 f(t)=\sum_{j\ge1}\frac{\psi(u_j-t)}{3u_j^2}\tau Q_\sigma(u_j).
$$
Its total nonnegative weight is uniformly bounded because a unit interval near $t$ contains $O(t^2)$ nodes. The superexponential padding error remains superexponentially small. For the smooth part $F(u)=\psi(u-t)E_\sigma(u)$ we have
$$
 |F^{(r)}(u)|\le C e^{\Theta t} H_0^r(r!)^2.
$$
Indeed Fourier inversion and the decay in §2 bound the kernel derivatives by a constant times $\int_0^\infty y^r e^{-c\sqrt y}dy=2(2r+1)!/c^{2r+2}$, which suffices by the central binomial bound. Apply the product rule and Schur §4's derivative estimate. For the compactly supported smooth function $F(x^{1/3})/(3x^{2/3})$, extended by zero to $x\le0$, the same Poisson calculation as there bounds the nonzero mode $l$ by
$$
 C e^{\Theta t}\left(
 \frac{3r/(t-1)^3+H_0r^2/(t-1)^2}{6\pi|l|}
 \right)^r .
$$
Taking $r=\lfloor\alpha t\rfloor$ with small fixed $\alpha>0$ and summing gives $O(e^{(\Theta-\xi)t})$ for some $\xi>0$. The zero mode is exactly $\int\psi(u-t)E_\sigma(u)du$. Thus
$$
 f(t)=\tau A_0+\tau\sum_w a_{\sigma,w}B(w)e^{wt}
       +O(e^{(\Theta-\xi)t}).
$$
Take $b=\max(\Theta/2,\Theta-\xi/2)$ and absorb all terms with $\Re w\le b$ into the remainder. The remaining sites have nonzero coefficients by Schur §4 and §2 here. They are nonreal, with conjugate symmetry from the real transform and the reflected zero pairs. The new coefficients have the decay of §1.

For $V(T)=(\log T)^3$ one may apply §1 on $[T+1,T+V(T)-1]$ directly, since halving its original width does not change the proof. To handle any stated $V$, use [Ingham's density estimate, stated here](https://arxiv.org/abs/2507.15184) at $\sigma_0=1/2+b$. Its exponent $3(1-\sigma_0)/(2-\sigma_0)<1$ yields $\sum_{\Re w>b}1/|\Im w|<\infty$ by dyadic summation. The total radius of the convolution in §1 is therefore bounded independently of $T$, and the available interval of centers eventually contains several periods of each fixed target. The same proof works on $[T+1,T+V(T)-1]$ with auxiliary step $T^{-3}$, since the base contribution $O(e^{b(T+V(T))})$ is negligible relative to any fixed target there. It gives a positive sampled $f(t)$ of size $\gg_w e^{(\Re w)T}$ for every sufficiently late block. All its contributing $u_j$ belong to $[T,T+V(T)]$. Bounded total weight gives the same lower order at one of these original nodes. Let $\Re w$ approach $\Theta$ after taking the lower limit. This proves (4).

If RH fails, the eventual successful scan and the lower estimate of Schur §5 now force the corresponding liminf of block maxima for the original loss to be at least $\Theta$. Under RH the scan is empty. The arithmetic assertion that this liminf is zero remains unproved.
