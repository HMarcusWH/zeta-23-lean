# What the exact Jacobi tail forces on the zero divisor

These are unconditional constraints and examples for the native theta approach. They separate a change of the leading polynomial factor from a change of the first exponential in a theta tail. They do not decide whether the Riemann xi function itself has a quartet.

Use the centered normalization of [Theta](../local/proofs/Theta.md),
$$
 X(z)=\xi(1/2+z)=\int_{\mathbb R} e^{zu}\Phi(u)\,du,\qquad
 \Phi(u)\asymp v^{9/4} e^{-\pi v},\qquad v=e^{2|u|}.
$$
The tails follow from the first Jacobi atom and evenness. All divisor counts below include multiplicity and both signs of the ordinate. For another transform $F$ let $D_F(T)$ count the zeros of $X$ through absolute height $T$ that are missing from $F$, with the positive difference of orders at each site. Extra zeros never subtract from this count.

## 1. Rigidity at the critical envelope

Suppose $|f(u)|\le C e^{a|u|}\Phi(u)$ with $a\ge0$, and $F(z)=\int e^{zu}f(u)du$ contains the entire zero divisor of $X$. Then
$$
 F(z)=R(z)X(z),\qquad R\text{ a polynomial},\quad \deg R\le\lfloor a/2\rfloor.
 \tag{1}
$$
In particular at $a=0$ a mass normalization determines $f$. An additional quartet requires $a\ge8$. The construction $Q(\partial_u)\Phi$ in [Insufficiency](../local/proofs/Insufficiency.md) attains this bound. Indeed a degree $k$ factor with leading coefficient $r_k$ gives $f=R(-\partial_u)\Phi$ by Fourier uniqueness, with $f/\Phi\sim r_k(2\pi v)^k$ at $+\infty$.

Here are the growth details. The transform and $X$ have $\log^+$ maximum $O(r\log(2+r))$ on $|z|=r$, by a gamma integral. For an entire quotient this bound persists. Jensen at zero for $X(0)\ne0$ bounds the circular mean of $\log^-|X|$ by that of $\log^+|X|$ plus a constant. The subharmonic Poisson upper bound on the disk of radius $2r$ then gives the assertion for the quotient. The same argument allows multiplying the numerator by any entire factor of finite exponential type.

Write $x=|\Re z|$, $y=|\Im z|$. From $|F(z)|\ll X(x+a)$ and Stirling's formula for the exact gamma factor, for $x\ge2$,
$$
 \log |F(z)/X(z)|\le C y^2/x+O_a(\log(2+|z|)) \qquad(y\le x).
 \tag{2}
$$
Indeed $\zeta(1/2+z)$ and its reciprocal are bounded on the right here, and evenness of $X$ covers the left. The loss of log modulus of gamma moving vertically is $O(y^2/x)$ by Stirling. On the real line $|F(x)/X(x)|\ll(1+|x|)^{a/2}$ using the real gamma ratio.

For any $\epsilon>0$ take $\theta>0$ small enough that on the rays of arguments $\theta,\pi-\theta$ the growth in (2) is less than $\epsilon r\sin\theta$ for large $r$. Multiply the quotient by $e^{i\epsilon z}$ and apply sector Phragmén–Lindelöf between those rays. The order bound above is sufficient since the opening is strictly less than $\pi$. Reflect the argument below the real axis. On the remaining narrow cones (2) suffices directly. Thus $F/X$ has zero exponential type. Divide by $(z+i)^k$ on the upper half-plane and $(z-i)^k$ on the lower, with $k=\lceil a/2\rceil$. The bounded real boundary values and zero type imply boundedness in each half-plane. For example, on a half-disk of radius $r$ the harmonic measure of the semicircle at a fixed interior point is $O(1/r)$, while the positive logarithm there is $o(r)$. Polynomial growth now gives a polynomial, with the sharper degree in (1) from the real bound. The same proof after multiplying by the finite missing divisor covers finitely many missing zeros, giving a rational quotient.

## 2. A sharp linear price for changing the leading exponential

Let $f$ be even, nonzero, possibly signed, with
$$
 |f(u)|\le C e^{A|u|}\exp(-\pi h^2 e^{2|u|}),\qquad h>1.
$$
Write $b=\log h$. Then
$$
 \boxed{\displaystyle\limsup_{T\to\infty}\frac{D_F(T)}{T}\ \ge\ \frac{2b}{\pi}.}
 \tag{3}
$$
In particular, suppose $Y$ is the transform of an even density agreeing with $\Phi$ through its exact first atom, with a difference $O(e^{A|u|} e^{-4\pi v})$. Either $Y=X$ or at least $(2\log 2/\pi-o(1))T$ original zeros are missing along some unbounded sequence. Apply (3) to $Y-X$, since the missing counts for $Y-X$ and $Y$ agree by the order of vanishing rule. This excludes every nontrivial finite rearrangement under the stated first-atom condition.

To prove (3), suppose the limsup is less than $d<2b/\pi$. The paired product over the missing divisor,
$$
 E(z)=\prod_{\{w,-w\}}(1-z^2/w^2),
$$
converges normally and has exponential type at most $\pi d/2$. Indeed if $D_*(t)$ counts missing sites in the disk of radius $t$, integration by parts gives
$$
 \log |E(z)|\le\int_0^\infty\frac{r^2D_*(t)}{t(t^2+r^2)}\,dt
 \le (\pi d/2)r+O(\log(2+r)),\qquad r=|z|.
$$
Here $D_*(t)\le D_F(t)$ and $D_*(t)=0$ near zero. The quotient $G=EF/X$ is entire. The gamma integral for the new envelope gives
$$
 |F(x+iy)|\ll (1+|x|)^C e^{-b|x|} X(|x|).
$$
Hence $G$ decays exponentially on both real rays. Also $G$ has finite exponential type by the same sector argument as above, this time fixing any small positive angle and taking a sufficiently large damping coefficient.

For clarity, an entire function of finite type cannot have this real decay unless it vanishes. If $|G(x)|\ll e^{-c|x|}$ and $|G(z)|\ll e^{B|z|}$, quadrant Phragmén–Lindelöf gives $|G(x+iy)|\ll e^{-c|x|+B|y|}$ by multiplying by the appropriate exponential in each quadrant. Its Fourier transform is analytic in $|\Im t|<c$, and vertical contour shifts show it is zero on $|t|>B$ on the real axis. Analytic continuation and Fourier uniqueness finish the contradiction.

There is also a weaker bound holding at **every** large height when $h>\sqrt2$. Jensen's formula and the same gamma integral yield
$$
 \int_0^T D_F(t)\frac{dt}{t}
 \ge \frac{2\log h-\log 2}{\pi} T - O(\log^2(2+T)).
 \tag{4}
$$
Indeed the mean log modulus for $F$ is at most
$\frac T\pi(\log(T/(2\pi h^2))-2+\log 2)+O(\log T)$
using $\int_0^{\pi/2}\cos t\log\cos t\,dt=\log2-1$. A zero at the origin only changes the logarithmic error. The integrated disk zero count for $X$ is
$\frac T\pi(\log(T/(2\pi))-2)+O(\log^2 T)$
by Riemann–von Mangoldt and bounded real parts. Subtraction gives (4). Since $D_F(t)\le\min(D_F(T),Ct\log T)$ for $t\le T$, splitting the integral at $D_F(T)/(C\log T)$ gives
$$
 D_F(T)\ge\left(\frac{2\log h-\log 2}{\pi}-o(1)\right)\frac{T}{\log\log T}.
$$

## 3. Sharpness even for positive densities

For any $h>1$ and any large prescribed cutoff, one can delete a symmetric sub-divisor above the cutoff and obtain a strictly positive even density with the envelope in §2 and
$$
 D_F(T)=dT+O(1),\qquad d=2\log h/\pi .
$$
The constant in $O(1)$ may depend on the cutoff. The following construction uses a gradual increase in the density of deletions. The gradual increase ensures positivity during the transition from the original kernel to the faster tail.

Fix $\eta>0$ so $d\eta\pi/2\le1/4$. For a large parameter $H$ prescribe the counting density on absolute heights
$$
 a_H(t)=d\eta\int_H^{H e^{1/\eta}}\mathbf 1_{q\le t}\frac{dq}{q}.
$$
Select a sub-divisor invariant under negation and conjugation with
$$
 D_H(t)=\int_0^t a_H(r)dr+O(1),
 \tag{5}
$$
where this error is uniform in $H$. To do this, partition heights above $H$ into consecutive intervals of a fixed sufficiently large length $L$. By Riemann–von Mangoldt with error $O(\log T)$, each such interval contains arbitrarily many sites as $H\to\infty$ if $L$ is chosen larger than the fixed error constants require. At interval endpoints round the cumulative target down to a multiple of four. Each increment can be selected using whole quartets and pairs of line pairs, since at most one line pair is left over on grouping into fours and the increments are bounded by $dL+4$. Counts within the intervals have bounded discrepancy as well.

Let $E_H$ be the paired product over these sites, $Y_H=X/E_H$. For $z=x+iy$, $x\ge2$, uniformly in $y,H$,
$$
 \begin{aligned}
 (\log E_H)'(z)&=\int_0^\infty a_H(t)\frac{z}{z^2+t^2}dt+O(1/x)\\
 &=d\eta\int_H^{He^{1/\eta}}\arctan(z/q)\frac{dq}{q}+O(1/x).
 \end{aligned}
 \tag{6}
$$
For each factor move $w$ to $i\Im w$ in $1/(z-w)+1/(z+w)$. The summed change is $O(1/x)$ by bounded counts per unit interval and the integral of $1/(x^2+t^2)$. Replacing the sum by the integral costs $O(1/x)$ by (5) and integration by parts, since $z/(z^2+t^2)$ is the half-sum of the two reciprocal terms. The arctangent branch is real on the positive ray. The error is analytic and its first two derivatives at $x\ge4$ are $O(1/x^2)$ and $O(1/x^3)$ by Cauchy.

Write $K=\log Y_H$ in the right half-plane $x\ge2$, real on the real axis. Stirling and the absolutely convergent logarithmic derivative of zeta give
$$
 K'(z)=\tfrac12\log(z/(2\pi))-d\eta\int_H^{He^{1/\eta}}\arctan(z/q)\frac{dq}{q}+O(1/x).
 \tag{7}
$$
For $y\ge0$ the imaginary part of $\arctan(z/q)$ is nonnegative, being
$\tfrac14\log((x^2+(y+q)^2)/(x^2+(y-q)^2))$.
Its integral over all $q>0$ with $dq/q$ is $(\pi/2)\arctan(y/x)$. Differentiate in $y$, integrate $\Re (q^2+z^2)^{-1}$ and use the value zero at $y=0$. Consequently
$$
 \Im K'(x+iy)\ge\tfrac14\arctan(y/x)-O(1/x).
$$
Integrating along the vertical line and absorbing the linear error gives, for some $c,C>0$ independent of $H$ and $x\ge x_0$ sufficiently large,
$$
 \left|\frac{Y_H(x+iy)}{Y_H(x)}\right|
 \le C\exp\{-c\min(y^2/x,|y|)\}.
 \tag{8}
$$
On the real axis (7) gives
$$
 K''(x)=\frac1{2x}-d\eta\int_H^{He^{1/\eta}}\frac{dq}{q^2+x^2}+O(x^{-2})\asymp1/x.
$$
The integral contribution is at most $1/(4x)$. Also $K'''(x+iy)=O(x^{-2})$ for $|y|\le x/2$, by (7) and differentiation under its integral. For fixed $H$ the limiting density $d$ gives
$$
 K(x)=\tfrac x2(\log(x/(2\pi))-1)-bx+O_H(\log x).
 \tag{9}
$$

The entire quotient $Y_H$ has log maximum $O_H(r\log(2+r))$ by the same Jensen argument as in §1. On $\Re z=\pm x_0$ it decays exponentially in $|y|$ by (8) and evenness. This holds throughout the intervening strip with a smaller exponent. Apply the maximum principle to $Y_H(z)e^{\pm i c' z+\epsilon z^2}$ there, then send $\epsilon$ to zero. Fourier inversion on the imaginary axis therefore gives a real even function with the shifted integral
$$
 f_H(u)=\frac{e^{-xu}Y_H(x)}{2\pi}
 \int_{\mathbb R}\frac{Y_H(x+iy)}{Y_H(x)}e^{-iyu}\,dy,\qquad x\ge x_0 .
 \tag{10}
$$
For $u$ large choose $x=2\pi h^2 e^{2u}$. Equations (8)–(10) give the asserted envelope with some finite $A$. In particular the bilateral transform is entire and equals $Y_H$.

To check positivity uniformly, set $u=K'(x)$. Rescale $y=r/\sqrt{K''(x)}$ in (10). For bounded $r$ the exponent after subtraction of $iyu$ is $-r^2/2+O(|r|^3/\sqrt x)$, uniformly in $H$. Equation (8) gives an integrable majorant independent of $H$ after rescaling. Thus the real integral in (10) is $(\sqrt{2\pi}+o(1))/\sqrt{K''(x)}$, strictly positive for all sufficiently large $x$ uniformly. The corresponding values of $u$ cover a common half-line $[U,\infty)$ by (7), the lower curvature bound and strict increase. On the remaining compact interval $[-U,U]$, $f_H\to\Phi$ uniformly as $H\to\infty$. Indeed $E_H\to1$ locally uniformly by (5), and (8) dominates (10) on a fixed vertical line. Positivity on that compact interval follows from $\min\Phi>0$ there. This proves sharpness. No assumption on how many original zeros lie on the critical line was used.

## 4. Every finite order at the first atom still allows a quartet

The distinction between (1) and (3) matters. Fix a positive integer $L$, any finite list of transform values and derivatives to be preserved, and any height cutoff. There are real even transforms $Y$ with the exact low divisor, an off-line quartet above the cutoff and a strictly positive, strictly log-concave density $f$. They can agree with $X$ on that finite list and satisfy
$$
 |(f-\Phi)^{(k)}(u)|\ll_{L,k} T^{-2}\Phi(u) v^k (1+v/T)^{-2L},\qquad v=e^{2|u|},
 \tag{11}
$$
for arbitrarily large $T$. The constants may depend on the fixed interpolation data. In particular every specified finite order in inverse powers of $v$ multiplying the first exponential can be preserved by choosing $L$ large enough. This statement concerns the spectral density alone. The examples need not be completions of ordinary Dirichlet series.

If there are already off-line sites arbitrarily high, use $Y=X$. Otherwise all sufficiently high zeros lie on the line. Pick two positive high ordinates $T-r,T+r$ with $r=O(1)$, allowing multiplicity. Such pairs exist arbitrarily high by Riemann–von Mangoldt. Use $\lambda=-z^2/T^2$, and write
$$
 a_1=(1-r/T)^2,\quad a_2=(1+r/T)^2.
$$
Choose a monic real polynomial $B_T(\lambda)$ with zeros at $-z_j^2/T^2$ of sufficiently high order for each of the prescribed points $z_j$ and their conjugates. Its degree $k_0$ is fixed, coefficients bounded and $B_T(1)\to1$. The condition $Y(0)=X(0)$ may always be included. Take $m\ge k_0+1+L$, $m\ge2$, and choose $m-2$ other positive ordinates $T_j$ so that $a_j=T_j^2/T^2$ stay in disjoint fixed compact intervals above 2 separated by positive gaps. Such ordinates exist by the same count. Put
$$
 D_T(\lambda)=\prod_{j=1}^m(\lambda-a_j),\qquad
 Y(z)=X(z)\left(1+\frac{B_T(\lambda)[c_T+d_T(\lambda-1)]}{D_T(\lambda)}\right).
$$
All poles cancel against the selected sites. Fix $0<\delta<1/2$ and choose real $c_T,d_T$ so the numerator of the full quotient vanishes at $\lambda_*=(1+i\delta/T)^2$. This gives the desired quartet. Both coefficients are $O(T^{-2})$. Indeed $D_T(\lambda_*)/B_T(\lambda_*)$ is $O(T^{-2})$ with imaginary part $O(T^{-3})$, since the first two factors multiply to
$$
 (\lambda_*-1-r^2/T^2)^2-4r^2/T^2.
$$
Solve the imaginary part first using $\Im\lambda_*=2\delta/T$. Each other root of the full numerator is real positive and close to its corresponding separated $a_j$, by opposite signs at the two ends of a small fixed interval around that root. These account for all roots. The original low divisor therefore remains exact.

To prove (11), expand the correction numerator in the monic basis $1,(\lambda-a_1),(\lambda-a_1)(\lambda-a_2),\ldots$. The new coefficients are still $O(T^{-2})$ and each term after cancellation has at least $L$ denominator factors. In the $z$ variable a remaining product of $l$ factors gives a constant of modulus $T^{2l}$ times $2l$ linear divisions by $z-w$ with $w$ imaginary and $|w|\asymp T$.

After $j$ such divisions the inverse density $p_j$ obeys
$$
 |p_j^{(k)}(u)|\ll_{j,k}\Phi(u) v^k (T+v)^{-j}
$$
for every fixed $k$. The starting bound is the differentiated Jacobi series. A division takes $p$ to
$$
 e^{-wu}\int_u^\infty e^{wt}p(t)dt=-e^{-wu}\int_{-\infty}^u e^{wt}p(t)dt
$$
as in [Theta](../local/proofs/Theta.md). The same identity holds for derivatives by translation and the transform zero. Use the integral towards the nearer tail, meaning the first at $u\ge0$ and the second at $u\le0$. The absolute integral gains $O(1/v)$ by the gamma tail bound. Integration by parts once, using the next derivative and that same tail bound, also gives a gain $O(1/T)$. Taking the smaller proves the inductive estimate. With the powers of $T$ restored this is (11).

For completeness, the curvature assertion can be checked directly. For $u\ge0$ write $x=\pi e^{2u}$ and $\phi_n$ for the individual positive Jacobi terms. Their log slopes and curvatures are
$$
 (\log\phi_n)'=\frac92+\frac3{n^2x-3/2}-2n^2x,\qquad
 (\log\phi_n)''\le-4n^2x.
$$
The log curvature of the sum is the weighted mean curvature plus the weighted variance of slopes. Bounding the variance around the first slope, use
$\phi_n/\phi_1\le2n^4 e^{-x(n^2-1)}$
and slope difference at most $2.2(n^2-1)x$ for $n\ge2$. The variance is at most
$$
 10x^2\sum_{n\ge2}n^8e^{-x(n^2-1)}<x.
$$
Indeed $x\ge3$ and $30\cdot2^8e^{-9}<0.95$ with successive ratios at most $(3/2)^8 e^{-15}$. Thus $(\log\Phi)''\le-3\pi v$ on both sides. By (11) the density is positive for large $T$, and its log curvature differs by $O(T^{-2}v^2(1+v/T)^{-2L})=O(v/T)$. Strict log concavity follows.

## 5. Even the exact gap permits a quartet at the sharp deletion density

Fix $h>1$, any height cutoff and any finite list of transform values and derivatives. There is an even real completion $Y$ with all its zeros in $|\Re z|<1/2$, the original divisor through the cutoff, a quartet above it, the specified data unchanged, and a strictly positive, strictly log-concave density satisfying
$$
 f(u)-\Phi(u)=O(v^{1/4} e^{-\pi h^2 v}).
 \tag{12}
$$
In particular this preserves every Jacobi term with index below $h$ on the two tails. If $X$ itself has off-line zeros arbitrarily high, it already supplies the assertion. Otherwise the construction below gives $Y\ne X$ with
$$
 D_Y(R)=\frac{2\log h}{\pi}R+O(1).
$$
Even the normalized gamma quotient changes by $O(h^{-x}/x^2)$ uniformly for $x=\Re z\ge 2$. This supplies no ordinary Euler product for the new function.

### Selecting an auxiliary product

Write $b=\log h$, fix a height above the cutoff and all interpolation sites so that higher zeros are on the line, and put $\tau_j=(j+1/2)\pi/b$ for $j\ge0$. We first choose positive line ordinates $s_j$ above this height such that the partial sums of $s_j-\tau_j$ are bounded, with large vacant intervals in the selected sequence.

Partition the positive ray into blocks of length $L=M\pi/b$ with $M$ a sufficiently large fixed integer. Each block contains $M$ ideal ordinates with mean the block center. By Riemann–von Mangoldt, for all sufficiently late blocks there are arbitrarily many actual positive ordinates in each outer quarter and in the middle third, since $L/4$ can exceed the required fixed length. Start at one such block boundary, replacing the finitely many earlier ideal ordinates by the same number of actual ones above the prescribed height and before this boundary. This is possible on taking the boundary large by the same count. For each later block use $M$ ordinates from the left quarter if the cumulative displacement is positive, from the right quarter otherwise. The increment has the compensating sign and absolute value at most $ML/2$. This bounds the partial sums including intermediate sums within a block. Multiplicities are available up to their orders. We can reserve any fixed finite number of additional early sites as well.

Set
$$
 E_0(z)=\prod_{j\ge0}(1+z^2/s_j^2).
$$
For each fixed $a>0$,
$$
 |E_0(x+iy)|\asymp_a e^{b|x|}\qquad(|x|\ge a).
 \tag{13}
$$
To see this, compare to $\cosh(bz)$ with ordinates $\tau_j$. For $g(t)=\log|1+z^2/t^2|$,
$$
 |g''(t)|\le\frac1{(t-y)^2+x^2}+\frac1{(t+y)^2+x^2}+\frac2{t^2}.
$$
The sum of linear terms $(s_j-\tau_j)g'(\tau_j)$ is bounded by partial summation, since $g'(\infty)=0$ and the integral of the displayed bound from $\tau_0$ up is uniformly bounded. The Taylor remainders are bounded in sum as well. Indeed the intervals joining $s_j$ and $\tau_j$ have uniformly bounded lengths, bounded overlap, and stay a positive distance from zero, so the integral form of the remainder suffices. This bounds the log modulus difference and proves (13).

On each fixed small disk about $iT$ for $T$ in the middle third of a sufficiently late block, $|E_0|$ is bounded above and below by positive constants uniform in $T$. To verify the lower bound inside $|x|<1$ compare with $x=1$ using the factors $|z-is_j||z+is_j|/s_j^2$. The loss in log modulus is bounded by a constant times $\sum_j ((y-s_j)^{-2}+(y+s_j)^{-2})$, uniformly bounded by the gap and bounded counts per unit interval. The upper bound follows from monotonicity in $|x|$. We take $L$ large enough that disks of radius two remain separated from the selected sites.

Choose a real even polynomial $P$ of degree $2k$ vanishing to the prescribed interpolation orders, including any needed conjugates, and take $k$ reserved positive line ordinates $l_j$ disjoint from its roots. Set
$$
 A(z)=\frac{P(z)}{E_0(z)\prod_{j=1}^k(1+z^2/l_j^2)}.
$$
For $|x|\ge1/2$ we have $|A(z)|\ll e^{-b|x|}$. On the disks above $|A|\asymp1$ for large $T$ and $|A'|\ll1$ on their concentric unit disks by Cauchy. The constants are independent of the block.

### A new quartet

In the vacant middle thirds pick pairs of actual ordinates $T-r,T+r$ with $T\to\infty$ and $r\to0$. This is possible because the counts on these fixed length intervals tend to infinity. Pick a sufficiently small fixed $d>0$ and set
$$
 \lambda_T=\frac{4d^2}{A(iT)},\qquad
 Y(z)=X(z)\left(1+\frac{\lambda_T T^2 A(z)}
 {(z^2+(T-r)^2)(z^2+(T+r)^2)}\right).
 \tag{14}
$$
The scalar is real and $O(d^2)$. Every pole cancels, including coincident sites counted with multiplicity. For $|x|\ge1/2$, the correction inside the parentheses is
$$
 O(d^2 e^{-b|x|}/x^2).
 \tag{15}
$$
Indeed in each quadratic denominator one distance is at least $T-r$ and the other at least $|x|$. Thus there are no zeros outside the open strip, on taking $d$ small. The correction tends uniformly to zero on the compact low rectangle in the strip because it is $O(d^2/T^2)$ there. The low divisor and finite interpolation data are preserved. Each pole removes its corresponding order from the original divisor, since the numerator of the correction does not vanish there. This gives the asserted count.

At $z=iT+\omega$, with $|\omega|\le1$, the equation for the new numerator after division by $T^2$ is
$$
 -4(\omega^2+r^2)+4d^2+O(d^2|\omega|+T^{-1})=0.
$$
The first term follows by expanding the two quadratics, and the error uses the uniform derivative bound. On $|\omega-d|=d/2$, the polynomial $4(d^2-\omega^2)$ has modulus at least $3d^2$. Take $d$ small first and $T$ large next. Rouché gives a zero with $\Re z>d/2$, hence a quartet by symmetry.

### The density

Write $J=Y-X$. Its poles are removable and its log maximum is $O_T(R\log(2+R))$ by the same Jensen argument as in §1. The bound (15) and Stirling on the two vertical lines $x=\pm2$ give exponential decay between them as well, using the strip argument in §3. Hence $J$ has an inverse Fourier density $j$ to which the shift in (10) applies. For $x\ge 2$ and $k=0,1,2$,
$$
 \int_{\mathbb R}|x+iy|^k|X(x+iy)|\,dy\ll x^{k+1/2}X(x).
$$
This follows as in (7)–(8) with no deletions, using the bound $C\exp(-c\min(y^2/x,|y|))$ for the gamma ratio with the polynomial factors included. On bounded $x$ intervals use fixed-strip Stirling. Therefore at $u\ge0$, with $x=2\pi h^2 v$, contour shifting and (15) give
$$
 |j^{(k)}(u)|\ll d^2 e^{-x(u+b)}x^{k-3/2}X(x)
 \ll d^2 v^{k+1/4}e^{-\pi h^2 v}.
$$
Here $X(x)\asymp x^{7/4}\exp(\tfrac{x}{2}(\log(x/(2\pi))-1))$ by the real gamma formula. Evenness gives the other tail. Thus $f=\Phi+j$ gives (12), has transform $Y$ by inversion and continuation, and is positive for small fixed $d$. The first two derivative bounds and $\Phi^{(k)}\ll v^k\Phi$ show its log curvature differs by $O(d^2 e^{-\pi(h^2-1)v})$ from that of $\Phi$, proving strict log concavity by §4.

## 6. Consequence for the native route

Exact knowledge of the leading Jacobi atom with a genuine gap rules out finite replacements by §2. Section 5 shows how a linear number of changes can evade the same constraint while keeping strict log concavity, low zeros, finitely many exact moments and any prescribed finite number of leading Jacobi terms. The construction permits a new quartet even as the proportion of missing zeros tends to zero. An intrinsic quartet of $X$ would already belong to the divisor used throughout. To exclude it still requires a global constraint on the actual Jacobi series or another argument controlling the required upper.
