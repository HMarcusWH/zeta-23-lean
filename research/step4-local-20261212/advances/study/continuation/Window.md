# A uniform lower bound at every cutoff on intervals of length four

**Theorem.** For the Riemann zeta Weil form in the normalization of [ExplicitFormula.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExplicitFormula.lean#L42-L87), every complex $C_c^2$ function supported in an interval of length at most four satisfies
$$
 W(f)\ \ge\ \exp(-1\,200\,001)\|f\|_2^2. \tag{1}
$$
This is a computer-assisted paper argument. Its external zero input is the published [Platt–Trudgian finite-height theorem](https://doi.org/10.1112/blms.12460) ([preprint](https://arxiv.org/abs/2004.09765)). The low-zero spacing used here is proved separately by integer arithmetic. The bound is deliberately small. The earlier $10^{-64}$ estimate is stronger at $K=3$ in its own range.

In particular both compressed parity forms on the three-moment sector have the same uniform lower bound for **all** cutoffs $K$ and $0<L\le4$. The unrestricted matrix consequence is given in §6. The proof uses no assertion about where the zeros above the verified height lie within the strip. A length bound is essential to this argument.

## 1. Two expressions for the same quadratic form

Translate the support into $[-2,2]$ and normalize $\|f\|_2=1$. For any test $g$ write $G(z)=\int g(v)e^{izv}\,dv$, and write $F$ for the transform of $f$. Put $z_\rho=(\rho-1/2)/i$ and $t_\rho=\Re z_\rho$. All zero sums count multiplicity and cover both signs. The explicit formula for $g*\widetilde g$, $\widetilde g(v)=\overline{g(-v)}$, gives
$$
\begin{aligned}
 W(g)&=\sum_\rho G(z_\rho)\overline{G(\bar z_\rho)}\\
 &=2\Re\big(G(i/2)\overline{G(-i/2)}\big)
 +\int_{\mathbb R}|G(t)|^2 D(t)\,\frac{dt}{2\pi}-\langle T g,g\rangle,\\
 D(t)&=\Re\frac{\Gamma'}{\Gamma}(1/4+it/2)-\log\pi,\\
 Tg(v)&=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\big(g(v+\log n)+g(v-\log n)\big).
\end{aligned} \tag{2}
$$
Restrict $T$ to the support interval with zero extension, so only finitely many shifts matter. Translation multiplies the transform by a phase which cancels even in the complex cross product. We have $|F(z)|\le2e^{2|\Im z|}$, and $F(z)=O_f((1+|\Re z|)^{-2})$ on the half-strip $|\Im z|\le1/2$ by two integrations by parts.

We will use
$$
 \sum_{|t_\rho|\ge1}\frac1{t_\rho^2}<4. \tag{3}
$$
Indeed the genus-one product of $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$ gives, by subtracting its two logarithmic derivatives at $1$ and $0$,
$$
 \sum_\rho \Re\frac1{\rho(1-\rho)}
 =2+\gamma_{\mathrm E}-\log(4\pi)<1.
$$
This uses reflection and the Laurent expansion at $1$. Every summand is positive, and for $|t_\rho|\ge1$ it is at least $t_\rho^2/(1+t_\rho^2)^2\ge 1/(4t_\rho^2)$.

## 2. A small value of the form forces a large transform value

For $\Re s>0$, compare the digamma limit $\lim_{n\to\infty}(\log n-\sum_{j=0}^{n-1}(s+j)^{-1})$ to its integral on each unit interval. The error in replacing it by $\log s$ has modulus at most $\int_0^\infty|s+x|^{-2}\,dx$. At $s=1/4+it/2$ this integral is at most 4 and, for $t\ne0$, at most $\pi/|t|$. Consequently
$$
 D(t)\ge-7,\qquad
 D(t)\ge\log(|t|/(2\pi))-\pi/|t|\quad(t\ne0).
$$
Thus $D>8.19$ for $|t|\ge24000$, and $D>19$ for $|t|\ge10^{10}$.

We need two elementary numerical bounds for the restricted shift operator,
$$
 \|T\|_{[0,4]}\le 8.1,\qquad \|T\|_{[0,4.1]}\le17. \tag{4}
$$
Here and below intervals indicate the $L^2$ space. For the second, the row sum counts each prime power up to 7 twice and those from 8 through 60 at most once since $2\log 8>4.1$. No larger one occurs. For the first, the following weighted row test is small enough to reproduce without any zero computation.

Divide $[0,4]$ into $M=512$ cells, ignoring endpoints. Put $Z=10^{12}$. For $n=p^j\le54$ let $k_n=\lfloor M\log n/4\rfloor$ and let $w_n$ be an integer upper bound for $Z\log p/\sqrt n$ as specified in §4. Use $v_i=0$ outside the cells. For $0\le i<M$ define
$$
 y_i(v)=\sum_n w_n\big[\max(v_{i+k_n},v_{i+k_n+1})+\max(v_{i-k_n},v_{i-k_n-1})\big].
$$
Start with $v_i=Z$ on every cell and replace $v_i$ simultaneously by $\lfloor(8Zv_i+y_i(v))/(16Z)\rfloor$ for 24 steps. The integer check gives $v_i>0$ and $10y_i(v)<81Zv_i$ on every cell. Each shift lands in one of the indicated two cells or outside the interval. Therefore the positive step function $v$ satisfies $Tv\le8.1v$ almost everywhere. The symmetric Schur bound follows from $2|g(x)g(y)|\le |g(x)|^2v(y)/v(x)+|g(y)|^2v(x)/v(y)$ integrated over the shifts. This calculation uses symmetry and nonnegative weights. It requires no sign assumption on the quadratic form.

Suppose $W(f)<1/20$. There exists
$$
 y\in[-24000,24000]\cup\{i/2,-i/2\},\qquad |F(y)|>10^{-4}. \tag{5}
$$
Otherwise the real-frequency mass in this interval is $\le48000\cdot10^{-8}/(2\pi)<8\cdot10^{-5}$ by integration, and the pole cost is at most $2\cdot10^{-8}$. By Plancherel, (2) and (4), the form is then at least $0.09-(8.19+7)8\cdot10^{-5}-2\cdot10^{-8}>1/20$.

## 3. Recovering a sample by Jensen's formula

The integer computation in §4 gives 74,350 positive ordinates $\gamma_j$ of critical-line zeros, one in each open interval $((k_j-1)/5,k_j/5)$ with $100\le(k_j-1)/5<k_j/5\le65000$. It proves
$$
 k_{j+1}-k_j\ge2,\qquad
 2\sum_j\log\frac{130000}{\max(24001,k_j/5)}>170000. \tag{6}
$$
Neither simplicity nor a complete count is needed. Adjoin their negatives to obtain $n=148700$ real nodes $x_1<\cdots<x_n$ separated by at least $1/5$.

**Claim.** Under (5), some node satisfies $|F(x_j)|>e^{-600000}$.

Suppose otherwise. Let $P$ be the Lagrange polynomial of degree $<n$ taking the values of $F$ at the nodes. In the closed disk $|z-y|\le R=130000$, all $|z-x_j|\le220000$. The denominator at node $j$ has modulus at least
$$
 5^{1-n}(j-1)!(n-j)!\ge\left(\frac{n-1}{10e}\right)^{n-1}
$$
by the binomial bound and the integral bound for $\log((n-1)!)$. Consequently throughout the disk
$$
 |P(z)|\le n\,41^{n-1}e^{-600000}<10^{-6}.
$$
The function $F-P$ has modulus at least $5\cdot10^{-5}$ at $y$. Its zeros include all the nodes, which lie strictly inside the disk. If $y$ were a node we already have a contradiction. Otherwise Jensen's formula and the bound on $F$ give
$$
 \sum_{j=1}^n\log\frac R{|x_j-y|}
 \le\log(2e+1)+\frac{4R}{\pi}-\log(5\cdot10^{-5})<166000.
$$
Here $2R|\sin\theta|$ has circular average $4R/\pi$, and the imaginary part of $y$ contributes at most 1 to the exponent. One can use radii tending to $R$ from below to avoid any boundary zero. On the other hand
$$
 |y-\gamma_j||y+\gamma_j|=|y^2-\gamma_j^2|\le\max(24001,k_j/5)^2+1/4,
$$
both for real $y$ in the interval and for the two imaginary possibilities. The additive $1/4$ lowers the paired logarithmic sum by at most $74350/(4\cdot24001^2)<1$ using $\log(1+v)\le v$. Hence the sum exceeds 169999 by (6), a contradiction.

## 4. Integer proof of the sampling data

Run `python3 -B Window_checks.py --brackets Window_brackets.txt` and verify its SHA-256 against the constant in [WeilWindow_checks.py](../../proofs/WeilWindow_checks.py). The default path uses `rotate.cpp` with a C++20 compiler supporting signed 128-bit integers. The `--python` flag gives the same, slower recurrence in Python. The input is just the parameters. Each line of the output gives the two endpoint numerators over 5. There are no downloaded zero positions.

**Elementary functions.** All high-precision quantities in this paragraph use integer units $1/D_0$ with $D_0=10^{40}$. The code uses Machin's identity $16\arctan(1/5)-4\arctan(1/239)$ with 50 terms at each argument. The alternating-series error and flooring cost less than 2000 units. For $1\le a/b\le2$, evaluate $2\sum_{j=0}^{47}u^{2j+1}/(2j+1)$ with $u=(a-b)/(a+b)$. The tail is at most $3/3^{97}$, less than one unit. The floored $u$ errs by at most one unit and the floored square by at most two. The Horner accumulator is bounded by $9/4$, with error bounded at the next step by $2+2(9/4)$ plus the preceding error divided by 9. The final multiplication therefore leaves error below 20 units. Binary range reduction gives integer approximants $L(n)$ to $D_0\log n$ with error below 1000 units for every integer used here, including $10^{10}$. Using $\log(2\pi Q)=\log Q+2\log 2+\log(\pi/2)$ gives error below 5000 units for $Q=5$. The operator test takes
$$
 w_n=1+\left\lfloor\frac{Z^2(L(p)+10^{10})}{D_0\lfloor Z\sqrt n\rfloor}\right\rfloor
$$
and checks both endpoints of the floor for $k_n$ with the same $10^{10}$ margin. The same margin is subtracted in (6).

To evaluate a complex exponential, reduce the angle modulo the approximate $2\pi$ to $[-\pi,\pi]$ up to rounding, quarter it, use the degree 42 Taylor recurrence, then square twice. All initial angle errors are below $10^9$ units by the preceding bounds and $t\le65000$. There are fewer than $10^6$ periods to remove, adding at most $4\cdot10^9$ units. The quarter angle has modulus below 1. Its Taylor tail is at most $3/43!$. At each Horner step division and floors add less than two units in complex norm and multiply the incoming error by at most one. Two squarings at norm below 2 still leave a total complex error $<10^{-20}$ including angle reduction. This very loose bound suffices.

**Dirichlet sum.** Set $N=16384$, $Q=5$, $S=2^{46}$. At $t=k/Q$, $500\le k\le325000$, $s=1/2+it$, approximate
$$
 A(t)=\sum_{j<N}j^{-s}+N^{-s}\big(1/2-iN/t\big),
$$
where the sum starts at 1. Start each amplitude at $\lfloor S/\sqrt j\rfloor/S$ and multiply at every step from $k=1$ by the fixed rounded $e^{-i\log j/Q}$ at scale $S$, flooring both product coordinates. Clipping either rotator coordinate to $[-1,1]$ cannot increase its distance from the true value. The complex rotator error is at most $1.42/S$, and the product floor costs at most $\sqrt2/S$. The error at step $k\ge1$ is at most $4k/S$ by induction from $1/S$ at step zero, since all approximate amplitudes have modulus below $1.000001$. The C++20 signed shifts implement floor division by $2^{46}$. Each product difference or sum has modulus below $4S^2$, and the running sums are below $2NS<2^{62}$. The total error for the first $N-1$ terms is below $0.001$, and that for the last term is below $0.001$ using $|1/2-iN/t|\le165$.

**Analytic error.** Apply [Euler–Maclaurin for zeta](https://dlmf.nist.gov/25.2) with the tail beginning at $N$ and the derivative of order 40 in the integral remainder. In addition to $N^{-s}(1/2+N/(s-1))$ the corrections are $B_{2j}(s)_{2j-1}N^{1-2j-s}/(2j)!$ for $1\le j\le20$, with rising factorials. The Fourier series of the periodic Bernoulli polynomials of even order $h\ge2$ gives $|B_h(\{u\})|/h!\le4/6^h$. Since $|s+j|\le65041$ for $0\le j\le39$, the sum of absolute corrections and the absolute remainder is at most
$$
 \frac4{6\sqrt N}\frac r{1-r^2}+\frac{4\sqrt N}{39}r^{40}<0.01,
 \qquad r=\frac{65041}{6N}.
$$
Replacing $N/(s-1)$ by $-iN/t$ costs at most $\sqrt N/(2t^2)<0.01$ after multiplication by $N^{-s}$.

**Real signs.** The functional equation makes $Z(t)=e^{i\theta(t)}\zeta(1/2+it)$ continuous and real for $\theta(t)=\Im\log\Gamma(1/4+it/2)-(t/2)\log\pi$ with the ordinary right-half-plane branch. Use
$$
 \theta_0(t)=\frac t2\left(\log\frac t{2\pi}-1\right)-\frac\pi8.
$$
For $z=1/4+it/2$, the [Stirling formula](https://dlmf.nist.gov/5.11) with first correction and periodic Bernoulli remainder bounds the error after the main logarithmic term by $1/(12|z|)+(1/12)\int_0^\infty|z+x|^{-2}\,dx$. The rest of the difference from $\theta_0$ is bounded by $(t/4)\log(1+1/(4t^2))+(1/4)\arctan(1/(2t))\le3/(16t)$. Together these are below $0.01$. Thus
$$
 \Re(e^{i\theta_0(t)}\zeta(1/2+it))=Z(t)\cos(\theta_0(t)-\theta(t))
$$
has the sign of $Z(t)$. The computed real projection differs from the left-hand side by less than $0.023$, including the exponential error times $|A(t)|<300$. Only computed magnitudes greater than $1/25$ are accepted. Discarding 7,043 uncertain endpoints leaves 77,452 opposite-sign pairs adjacent on the original grid with both endpoints accepted. Skip any pair sharing an endpoint with the last retained pair. The resulting 74,350 disjoint closed intervals each contain a zero in their interior by continuity. The lower sum in (6) after downward error allowances exceeds 192,634.

## 5. Splitting the frequencies without dropping any unknown zero

The large sample by itself cannot control the absolute tail for functions with arbitrarily high Fourier modes. We localize the transform, average exactly, and use different sides of (2) in two parts of the average.

Let $m=10^7$, $a=1/20$, $Y=10^{12}$. Convolve $m$ copies of the unit-mass uniform density on $[-a/m,a/m]$ to form $\psi$. It has support in $[-a,a]$, $c=\|\psi\|_2^2\ge1/(2a)=10$ and transform
$$
 \Psi(z)=\left(\frac{\sin(az/m)}{az/m}\right)^m,\qquad
 |\Psi(x+iy)|\le e^{a|y|}\min\big(1,(m/(a|x|))^m\big). \tag{7}
$$
This follows both from the integral for each box and the sine formula. Use the continuous value at zero. Put $h_v=f*(\psi(u)e^{-ivu})$ for real $v$. Its transform is $F(z)\Psi(z-v)$ and its support has length at most $4.1$. **The averaging identity** is
$$
 \int_{\mathbb R} W(h_v)\,\frac{dv}{2\pi c}=W(f). \tag{8}
$$
Indeed, for each fixed $z$ with $|\Im z|\le1/2$, the two functions of $v$ given by $\Psi(z-v)$ and $\Psi(\bar z-v)$ are Fourier transforms with negative sign of $\psi(u)e^{izu}$ and $\psi(u)e^{i\bar z u}$. Their inner product with measure $dv/(2\pi)$ is exactly $c$. The integral of the absolute product is at most $e^a c$ by Cauchy–Schwarz. This and (3) justify interchanging the sum and integral. In particular (8) holds for a hypothetical off-line pair with its **cross product**.

Write $d\nu(v)=dv/(2\pi c)$. The following loose estimate follows by integrating the power in (7). For $|\Re z|\le10^{10}$, $|\Im z|\le1/2$,
$$
 \int_{|v|>Y}|\Psi(z-v)|^2\,d\nu(v)
 \le\frac{2 e^aY}{2\pi c(2m-1)}
 \left(\frac m{0.99aY}\right)^{2m}<e^{-10^8}. \tag{9}
$$
The base is smaller than $1/4000$.

**Central modulations $|v|\le Y$.** Use the zero side. By the finite-height theorem all terms with $|t_\rho|\le3Y$ are nonnegative. There is no real strip zero since the alternating eta series is positive on $(0,1)$, and reflection gives the negative ordinates. Each real sample node $x_j$ has total normalized window mass 1. By (9), more than half of it is present in the central integral. If $W(f)<1/20$, §§2–3 therefore give a contribution exceeding $\tfrac12e^{-1200000}$ from one term alone.

For $|t_\rho|>3Y$ we have $|t_\rho-v|\ge 2|t_\rho|/3$. With $A=3m/(2a)=3\cdot10^8$, use (7) twice and (3). The absolute error in this part of the central integral is at most
$$
 \frac{2Y}{2\pi c}\,4e^{2+a} A^2
 (10^{-4})^{2m-2}\sum_{|t_\rho|>3Y} t_\rho^{-2}
 < e^{-10^8}. \tag{10}
$$
Here $A/(3Y)=10^{-4}$. This estimate is independent of every derivative norm of $f$.

**Outer modulations $|v|>Y$.** Use the arithmetic side. Subtracting $17\|h_v\|_2^2$ pays the entire shift cost by (4). In the remaining integral $D(t)-17$ is positive for $|t|\ge10^{10}$ and bounded below by $-24$ elsewhere. Apply (9), Tonelli to the absolute low-frequency cost, and $\int |F(t)|^2dt/(2\pi)=1$. This costs at most $24e^{-10^8}$. The two poles together cost at most $8e^2 e^{-10^8}$ by (9) and Cauchy–Schwarz. No upper estimate on the positive high-frequency piece is needed.

Now (8) gives, whenever $W(f)<1/20$,
$$
 W(f)\ge\tfrac12 e^{-1200000}-(25+8e^2)e^{-10^8}>e^{-1200001}.
$$
The other case is immediate. Undoing normalization proves (1).

## 6. The actual canonical matrix, with or without the boundary moments

First, (1) passes to a bounded-variation function $f$ supported in $[-2,2]$ if $W$ is defined by the absolutely convergent zero side. To see this, contract the support about zero by factors tending to 1 from below, then mollify with smooth probability densities in the freed margin. The resulting smooth functions converge in $L^2$ and $L^1$, with uniformly bounded $L^1$ norms and total variations on the line. Integration by parts against the distributional derivative bounds all their transforms by $C/(1+|\Re z|)$ on $|\Im z|\le1/2$. Apply dominated convergence using (3). This step covers the jumps of a raw trigonometric vector and avoids any use of an explicit formula outside its smooth test class.

For $0<L\le4$, any integer $K\ge0$, real coefficients $u_j$ and frequencies $\alpha_j=2\pi j/L$ set
$$
 f(v)=L^{-1/2}\mathbf1_{[0,L]}(v)\sum_{j=-K}^K u_j e^{i\alpha_jv}.
$$
Its squared norm is $\sum u_j^2$. The even part of $C(y)=\int f(v+y)\overline{f(v)}\,dv$ is precisely the source dictionary test. For $0\le y\le L$ the real part of each diagonal term without coefficients is $(1-y/L)\cos(\alpha_j y)$ and that of the $(j,k)$ term for $j\ne k$ is
$$
 \Re\frac{e^{i\alpha_k y}-e^{i\alpha_j y}}{2\pi i(j-k)}
 =\frac{\sin(\alpha_j y)-\sin(\alpha_k y)}{2\pi(k-j)}.
$$
These are the entries of half the project's $q$-basis. For negative $y$ use conjugation, and outside the support all entries vanish. Its transform is half the sum of $F(z)\overline{F(\bar z)}$ and the same expression at $-z$. Because $z\mapsto-z$ preserves the zero multiset, its zero sum is exactly $W(f)$.

The pinned source identifies this sum for **every real coefficient vector** through [the dictionary transform](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/DictionaryKernelEFExtension.lean#L29-L39), [the zero-side equality](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/DictionaryZeroSideBridge.lean#L36-L45) on the zeta seam and [the canonical source normalization](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/SourceNormalizationRepair.lean#L161-L164). Hence
$$
 M_{\mathrm{canonical}}(L,K)\ \succeq\ e^{-1200001}I.
$$
The real symmetric matrix extends to complex vectors by splitting real and imaginary parts. Compression preserves the lower bound. On the three-moment sector one can also apply (1) directly since the function and its first two derivatives vanish at the endpoints, as used in [BoundaryFlatFiniteWeil](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/BoundaryFlatFiniteWeil.lean#L62-L75).

This proves a continuum of finite-aperture statements on paper. The historical numerical panel records are unchanged. The proof does not provide the unbounded apertures required by C1, or any location theorem for high zeros.
