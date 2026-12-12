# Positive Weil forms on bounded intervals

12 December 2026 • Research proof for the Zeta-23 spectral path

**Summary.** Section 8 gives a lower bound with no Fourier cutoff on intervals of length at most $5.87$. Sections 1–7 cover two larger ranges with cutoffs. The proof uses the Encabulator for 88 rational linear programs. Section 9 quantifies the dependence on finite-height verification. The independent upper at unbounded lengths remains open.

## 1. Claim and normalization

Let $H(L,K)$ be the physical Hermitian Weil matrix on the $d=2K+1$ orthonormal modes $L^{-1/2}\exp(-2\pi i j x/L)$ on $[0,L]$, extended by zero, $|j|\le K$. Include the poles in the explicit formula. Reversing the index convention leaves the eigenvalues unchanged. This is the matrix in [the project's spectral convention](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/linkup/Matrix.md) and [the Encabulator source profile](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/WEIL-SOURCE.md) at $L=49/4$, $K=4$.

**Theorem.** The matrix is strictly positive definite for all real $L$ and all nonnegative integer $K$ in either row below. Section 7 extends both rows down to every positive length below four and gives an explicit eigenvalue floor. The proof uses the published finite verification of the Riemann zeta zeros, and no global assertion about their location.

| Case | Interval | Maximum $K$ | Maximum $d$ | Strip width $B$ |
|---|---:|---:|---:|---:|
| Wide | $4\le L\le 16$ | 500,000 | 1,000,001 | 20,000 |
| Long | $4\le L\le 40$ | 16 | 33 | 1,500,000,000 |

This is a proof with two small rational linear programs. The large matrices are never formed. The LP replays verify the rational bounds at the end of the argument. They do not prove the preceding analytic inequalities. The existing Encabulator source checker itself remains limited to the specified nine-dimensional matrix.

Write $z_\rho=(\rho-1/2)/i=\gamma+i v$, with $|v|<1/2$. Count multiplicities. Let $a_j$ be arbitrary complex coefficients, not all zero, $\omega_j=2\pi j/L$ and
$$
 D(z)=\prod_{j=-K}^K(z-\omega_j), \qquad
 P(z)=\sum_{j=-K}^K a_j\,\frac{D(z)}{z-\omega_j}.
$$
Then $P\ne0$ by evaluating at the distinct nodes. Write $P^\#(z)=\overline{P(\bar z)}$. Direct integration of each Fourier mode gives
$$
 a^*H(L,K)a=\frac2L\sum_\rho h_0(z_\rho),\qquad
 h_0(z)=(1-\cos Lz)\frac{P(z)P^\#(z)}{D(z)^2}.                 \tag{1}
$$
Double zeros cancel the apparent singularities of $h_0$. The paired product is $F(z)F^\#(z)$ for the transform of the original test, not its absolute square off the line. Formula (1) follows from the compact explicit formula by smoothing. For each fixed input, the transforms are $O((1+|\Re z|)^{-1})$ in the strip and the smooth approximation multipliers are uniformly bounded there. The site sum is absolutely summable by the unit interval zero count. On the physical side the approximations converge in the log-weighted Fourier norm, and on a fixed enlarged compact interval there are only finitely many prime shifts.

## 2. A positive remainder on every verified site

Choose
$$
 A=10^{12},\quad H_*=3A,\quad m=\max(33,d),\quad k=m-d,\quad
 J(z)=z^{2k}D(z)^2,\quad Q(z)=z^kP(z).
$$
Use the functions
$$
 V(z)=\frac{Q(z)Q^\#(z)}{J(z)+A^{2m}},\quad
 h(z)=(1-\cos Lz)V(z),\quad I=\int_{\mathbb R}V(t)\,dt .
$$
Here $I$ is finite and strictly positive. On the real line $h=h_0J/(J+A^{2m})$ by continuity, so $h_0-h\ge0$. This particular denominator is important. It both cancels the real nodes and makes the unfiltered remainder extremely small on distant sites.

By [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) every nontrivial site with $|\gamma|\le H_*$ is real. It suffices to prove
$$
 \frac{2\pi}{I}\left(\sum_\rho h(z_\rho)-
       \sum_{|\gamma|>H_*}|h_0(z_\rho)-h(z_\rho)|\right)>\frac12. \tag{2}
$$
The first sum is real by conjugation. This will give a lower bound $I/(2\pi L)$ in (1). The dependence of $I$ on the whole vector matters. This is not a uniform eigenvalue estimate independent of dimension.

## 3. Uniform control of the rational weight

Define $V_0=QQ^\#/(z^{2m}+A^{2m})$, $I_0=\int V_0(t)dt$ and $\Omega=2\pi K/L$. For $|\Im z|\le B$,
$$
 |J(z)-z^{2m}|\le 10^{-5}|z^{2m}+A^{2m}|.                      \tag{3}
$$
Indeed $Bm/A\le1/20$, and $\Omega$ is at most 800,000 in the wide case and 26 in the long case. For $|z|<A/2$, the paired factors $z^2-\omega_j^2$ give $|J|\le(0.26 A^2)^m$ and the claim follows from $m\ge33$. For $|z|\ge A/2$ the argument of $z^{2m}$ modulo $2\pi$ has magnitude at most $2m\arcsin(2B/A)<0.21$. Thus $|z^{2m}+A^{2m}|\ge |z|^{2m}$. The relative product error in
$$
 J(z)/z^{2m}=\prod_{j=1}^K(1-\omega_j^2/z^2)^2
$$
is bounded by $\exp(4m\Omega^2/A^2)-1<4\cdot10^{-6}$. In particular both weights are analytic on the strip, with $I_0\le(1+10^{-5})I$.

Factor $z^{2m}+A^{2m}=S S^\#$ where the monic $S$ has its roots in the lower half-plane. Write their depths as $b_j=A\sin(\pi(j+1/2)/m)$ for $0\le j<m$. Then
$$
 \min b_j\ge A/m,\qquad \sum_j b_j^{-1}\le m(2+\log m)/A.
$$
For the sum use the chord bound $\sin(\pi x)\ge2\min(x,1-x)$, pair the two ends and bound $\sum_{j=1}^{\lfloor(m-1)/2\rfloor}1/(j+1/2)$ by the integral starting at zero.

For $0\le y\le B$ the horizontal $L^2$ norms of $Q/S$ and $Q^\#/S$ at height $y$ are at most $\sqrt{I_0}$. These strictly proper rational functions are analytic in the upper half-plane. Equivalently, the Fourier representation of each lower-pole fraction on the line acquires a multiplier of modulus at most one on translation upwards, by the Laplace integral for each power. The real-axis norms follow from $|S(t)|^2=t^{2m}+A^{2m}$. Moreover
$$
 |S(t+iy)/S^\#(t+iy)|\le\prod_j\frac{b_j+B}{b_j-B}
 \le\exp\left(\frac{2Bm(2+\log m)}{A(1-Bm/A)}\right)<1.92 .
$$
The exponent is below $0.65$ in both rows. Multiplying the two fractions and this ratio, then using Cauchy–Schwarz and reflection, gives $\int |V_0(t+iy)|dt\le1.92 I_0$. Equation (3) therefore implies
$$
 \int |V(t+iy)|\,dt\le2I\quad (|y|\le B),\qquad
 |\widehat V(u)|\le 2I e^{-B|u|},                                \tag{4}
$$
where $\widehat V(u)=\int V(t)e^{-iut}\,dt$. Shift contours for the last bound. The rational decay is quadratic or better. The Cauchy formula on the two strip boundaries gives
$$
 |V(x+iy)|\le 2I/(\pi(B-|y|))\quad (|y|<B).
 \tag{5}
$$
The same inequality holds for $V_0$ with $I_0$ in place of $I$.

## 4. A bound for every omitted zero

The reversed weight $V_*(z)=(A/z)^2 V_0(A^2/z)$ belongs to the same unperturbed class as $V_0$. Its polynomial is $A^{1-m}z^{m-1}Q(A^2/z)$, of degree at most $m-1$. Substitution on the two half-lines gives the same real integral $I_0$. For $|\Re z|>H_*$, $|\Im z|\le1/2$, the imaginary part of $A^2/z$ has absolute value below one. Hence (3) and (5) for the reversed weight give
$$
 |V(z)|\le 3 I A^2/(B|z|^2),\qquad
 |A^{2m}/J(z)|\le 2\cdot 3^{-66}.
$$
The second estimate uses the product error in §3. Since $h_0-h=h A^{2m}/J$ here,
$$
 \frac{2\pi}{I}\sum_{|\gamma|>H_*}|h_0(z_\rho)-h(z_\rho)|
 \le\frac{2\pi\cdot24(1+\cosh(U/2))A^2}{B\,3^{66}}<10^{-5},       \tag{6}
$$
where $U=16$ or $40$ is the upper interval endpoint paired with its own $B$. We used $\sum_{|\gamma|>H_*}\gamma^{-2}<4$. Indeed the Hadamard product and functional equation give $\sum_\rho\Re(1/(\rho(1-\rho)))=2+\gamma_E-\log(4\pi)<1$, with positive terms. For $|\gamma|\ge1$ each term is at least $1/(4\gamma^2)$ by bounding $|\rho|^2|1-\rho|^2$ by $(1+\gamma^2)^2$.

## 5. Estimating the filtered sum

Use the [Guinand–Weil formula, Carneiro and Milinovich, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7) in angular frequency:
$$
 \begin{split}
 2\pi\sum_\rho h(z_\rho)={}&2\pi(h(i/2)+h(-i/2))+
 \int_{\mathbb R} h(t)\mathcal D(t)\,dt\\
 &-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
       (\widehat h(\log n)+\widehat h(-\log n)),\\
 \mathcal D(t)={}&\Re\,\psi(1/4+it/2)-\log\pi ,
 \end{split}                                                     \tag{7}
$$
where $\psi$ here is the digamma function. The strip and decay hypotheses follow from §3. One may average $h(z)$ and $h(-z)$ since the sites are symmetric. We work in units of $I$ on the right of (7).

**Gamma term.** Put $g(x)=(x+1/4)/((x+1/4)^2+t^2/4)$. On $x\ge1$ it is unimodal and bounded by $0.8$. Thus $\sum_{j=1}^N g(j)\le\int_1^N g(x)\,dx+0.8$ by summing on either side of a maximum, or by integrating the lengths of superlevel intervals. In the digamma limit $\log N-\sum_{j=0}^N g(j)$ this gives
$$
 \mathcal D(t)\ge\log|t|-2.8-4/(1+4t^2).
$$
Use $\log(2\pi)+0.8<2.8$. By (4), $|\int h/I-1|\le2e^{-BL}$. The real density $h/I$ is nonnegative, bounded by $4/(\pi B)$ by (5). Integrating the negative part of $\log(|t|/B)$ costs at most $8/\pi$ since $\int_0^B\log(B/t)dt=B$. The rational term costs at most $8/B$. Consequently
$$
 \int h(t)\mathcal D(t)\,dt/I
 \ge \log B-2.8-8/\pi-8/B-10^{-6}
 > \begin{cases}4.54&\text{wide},\\15.77&\text{long}.\end{cases}   \tag{8}
$$

**Poles.** By (5) their absolute cost in (7) divided by $I$ is at most
$$
 p(L)=(12+4e^{L/2})/(B-1/2).
$$

**Prime powers.** Put $T=B-1/2$, $b(L)=L e^{-L/2}$ and $u(L)=e^{L/2}(2L/T+1/T^2)$. Equation (4) and $\widehat h(s)=\widehat V(s)-(\widehat V(s-L)+\widehat V(s+L))/2$ bound the prime cost divided by $I$ by $2Y+10^{-8}$ where
$$
 Y=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}e^{-B|\log n-L|}.
$$
The unshifted and wrong-sign tails together cost at most $6\sum_{n\ge2}n^{-B}$ since $(\log n)/\sqrt n\le1$.

For $q=1,2,6,30$ let $r=\varphi(q)$ and $s$ be the number of its distinct prime factors. Then
$$
 Y\le C_q(L)+10^{-8},\qquad
 C_q(L)=(r+s)b(L)+(r/q)u(L).                                    \tag{9}
$$
To prove it, majorize the weights by $f(x)=(\log x)x^{-1/2}e^{-B|\log x-L|}$ on $x\ge1$, zero below. This function increases to its maximum $b(L)$ at $e^L$ and decreases thereafter. Its integral is at most $u(L)$ by setting $x=e^{L+v}$ and integrating the two exponentials. On each reduced residue class the sum costs at most the maximum plus the integral divided by $q$, by counting points of an arithmetic progression in each superlevel interval. All remaining prime powers have base dividing $q$. For each of these $s$ primes the nearest power in log distance costs at most the maximum. All others together cost at most $2e^{-B\log(2)/2}/(1-e^{-B\log 2})$ per prime, by spacing and $(\log n)/\sqrt n\le1$. This proves (9).

## 6. Two exact Encabulator programs

All $C_q$ and $p$ are convex on $[4,U]$. In particular $b''(L)=(L/4-1)e^{-L/2}$. Let $x_0,x_1\ge0$ sum to one, with $L=4x_0+Ux_1$. With all costs rounded **up** to multiples of $10^{-8}$ at the endpoints, maximize
$$
 2y+p(4)x_0+p(U)x_1,\qquad
 0\le y\le C_q(4)x_0+C_q(U)x_1\quad(q=1,2,6,30).
$$
The point with $y=\max(0,Y-10^{-8})$ is feasible. Introduce four nonnegative slack variables and negate the objective for the Encabulator's equality-form minimizer. Each program has five rows and seven variables. The independently supplied goal is computed by intersecting the lines of the upper constraints and checking their endpoints. The software constructs the proof separately and verifies its primal and dual data. The true quantity is at most the LP maximum plus the tail allowances.

| Case | Exact LP maximum | Gamma floor less LP cost and $10^{-4}$ |
|---|---:|---:|
| Wide | $15065625432481063/3732796200000000$ | $>0.5038$ |
| Long | $301880603/20000000$ | $>0.6758$ |

The $10^{-4}$ covers (6) and all small prime tails. Both rows give (2). Therefore $a^*H(L,K)a>I/(2\pi L)>0$ for every nonzero vector in the stated ranges.

[run.py](run.py) reconstructs the rational constants and LPs, calls the pinned Node planner, verifies each solution with Node and both regular and optimized Python, and requires rejection of a changed objective. The program writes the proofs, independent goals and admissions to the output directory. No native proof-verifier receipt is asserted. The analytic translation and the general theorem are paper mathematics.

## 7. Short lengths and a quantitative bound

The same two cutoffs apply for **every** $0<L<4$. For $1/20\le L<4$ use the same parameters as above, but allow relative error $0.017$ in (3). In the wide row $\Omega<63\cdot10^6$, and in the long row $\Omega<2100$. Thus $4m\Omega^2/A^2<0.016$. Since $e^{0.016}-1<0.017$ and $1.92\cdot1.017/0.983<2$, the bounds (4) and (5) persist. Reversal in §4 still costs less than the factor $3$ there. The bound on $A^{2m}/J$ also persists. We have $BL\ge1000$ in (8). Now use (9) with $q=1$ alone. The maximum is still at $e^L$ since $L>1/(B+1/2)$. We have $b(L)\le 2/e<1$, $e^{L/2}<8$, $u(L)<0.004$. The total prime cost is below $2.01$, and $p(L)<0.003$. This proves (2) also on this interval.

For $0<L\le1/20$, center the original support, normalize $\|f\|_2=1$ and let $F$ be its transform. The probability density $|F(t)|^2/(2\pi)$ is bounded by $L/(2\pi)$ by Cauchy–Schwarz. In the digamma bound of §5, replacing $\log|t|$ by $\log(\pi/L)$ costs at most one from the negative part, by integrating on $|t|\le\pi/L$. The rational term costs at most $L$. There are no prime shifts, and the pole cost is bounded by $2Le^{L/2}$ since $|F(\pm i/2)|\le\sqrt L e^{L/4}$. The compact explicit formula therefore gives, for every cutoff,
$$
 W(f,f)\ge\log(\pi/L)-2.8-1-L-2Le^{L/2}>0 .
$$

For $1/20\le L\le U$ an explicit lower bound in the original coefficient norm follows from polynomial interpolation. Namely,
$$
 I\ge\frac{2^{-2k-2}A^{1-2d}}{d^3\,7^{2d-2}}
       \left(\frac{2\pi}{L}\right)^{2d-2}(K!)^4\|a\|_2^2 .          \tag{10}
$$
In fact, on $[A/2,A]$ we have $0\le J(t)\le t^{2m}$ and $V(t)\ge 2^{-2k-1}A^{-2d}|P(t)|^2$. Map this interval to $[-1,1]$ by $x=4t/A-3$. The images of all $\omega_j$ have modulus less than $3.1$. The Legendre polynomials of degree $r$, normalized to one at one, have modulus at most $7^r$ there by the three-term recurrence and $6.2+1/7<7$. Their squared norms on the original interval are $A/(2(2r+1))$. Expanding $P$ in these polynomials and applying Cauchy–Schwarz gives
$$
 |P(\omega_j)|^2\le(2d^2/A)7^{2d-2}\int_{A/2}^A |P(t)|^2\,dt .
$$
Choose $|a_j|^2\ge\|a\|_2^2/d$. Then $|P(\omega_j)|=|a_j D'(\omega_j)|$ and the derivative has magnitude $(2\pi/L)^{d-1}(K+j)!(K-j)!\ge(2\pi/L)^{d-1}(K!)^2$. Combining these inequalities gives (10). Together with (2) this gives a very small explicit eigenvalue floor. The strong dimension dependence precludes passing to the whole operator by this lower bound alone.

## 8. Removing the cutoff on short intervals

**Full interval theorem.** Every complex smooth test supported on an interval of length $L\le5.87$ satisfies
$$
 W(f,f)\ \ge\ \exp(-6.5\cdot10^{12})\|f\|_2^2 .                    \tag{11}
$$
This includes every $H(L,K)$, with arbitrary finite $K$, by the same argument for piecewise smooth tests. The earlier [length-four proof](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/advances/study/continuation/Window.md) gives a better floor where it applies. Here the starting point is a different filter, with compact support in the physical variable. We only need the finite height theorem and the explicit formula as in §§2 and 5, plus elementary estimates and a finite Schur bound. We never need to compute individual ordinates.

### 8.1. A compact filter with many vanishing moments

Translate the support to be centered at zero. Put
$$
 T=3\cdot10^{12},\quad \delta=1.6/T,\quad p=50\,000\,000\,000,\quad
 n=p-10\,000,\quad M=2n+2 .
$$
Let $s(w)=\sin(w)/w$ with its removable value. Define the coefficients and multiplier by
$$
 s(w)^{-2p}=\sum_{j\ge0} c_j w^{2j}\quad(|w|<\pi),\qquad
 \Phi(z)=1-s(\delta z)^{2p}\sum_{j=0}^n c_j(\delta z)^{2j}.
$$
Euler's product for sine gives $c_j\ge\pi^{-2j}$ from the first factor and positivity of all coefficients. The order of the zero of $\Phi$ at zero is exactly $M$. For $|\delta t|<\pi$ on the real axis we have $0\le\Phi(t)\le1$ by truncation. For $|\Re z|\ge T$, $|\Im z|\le1/2$, positivity at $\pi/2$ bounds the partial polynomial by
$$
 \left(\frac{|\delta z|}{\pi/2}\right)^{2n}(\pi/2)^{2p}.
$$
Since $|\sin(\delta z)|\le\cosh(\delta/2)$ and $\cosh(\delta/2)^{2p}<2$, we obtain
$$
 |1-\Phi(z)|\le2\left(\frac{\pi}{3.2}\right)^{20000}
       (T/|\Re z|)^{20000}<2\cdot10^{-100}(T/|\Re z|)^2.           \tag{12}
$$
The subtracted term is nonnegative on the whole real axis, so $0\le\Phi\le1$ everywhere there.

Write $F(z)=\int f(x)e^{izx}dx$ and $G=\Phi F$. Then $G$ is the transform of a test $g$ of support length at most $L+4p\delta<5.98$, centered at zero. Indeed $s(\delta z)^{2p}$ is the transform of the convolution of $2p$ uniform densities on $[-\delta,\delta]$. Multiplication by the polynomial takes derivatives up to $2n<2p-1$, which are integrable since each convolution factor differentiated once gives a finite signed measure and at least one factor remains. The support bound and the regularity needed for the compact explicit formula follow directly.

Let $E=\|g\|_2^2$. The size loss in this step is finite even uniformly over all tests. For $1/4\le|t|\le T$, $s(\delta t)\ge1/2$ and the first omitted term gives
$$
 \Phi(t)\ge 2^{-2p}(\delta/(4\pi))^M>e^{-3.2\cdot10^{12}} .
$$
Indeed $M<2p$ gives $2^{-2p}(\delta/(4\pi))^M\ge(\delta/(8\pi))^{2p}$ with $\log(8\pi/\delta)<32$. The same lower bound holds outside by (12). The mass of $|F|^2/(2\pi)$ on $|t|<1/4$ is at most $5.87\|f\|_2^2/(4\pi)<\|f\|_2^2/2$. Consequently $E\ge e^{-6.4\cdot10^{12}}\|f\|_2^2/2$.

### 8.2. Comparing the two zero sums

At every verified site the contribution for $f$ dominates the one for $g$ because $\Phi$ lies in $[0,1]$ there. For the other sites the original product equals $G(z)G^\#(z)/\Phi(z)^2$, since $\Phi^\#=\Phi$. By (12) the absolute departure of the reciprocal factor from one is at most $10^{-98}(T/|\Re z|)^2$. Cauchy–Schwarz gives $|G(z)G^\#(z)|\le5.98 e^{2.99}E$ throughout the half-unit strip. Applying the inverse-square sum of §4 proves
$$
 W(f,f)\ge W(g,g)-10^{-60}E .                                    \tag{13}
$$

### 8.3. The gamma and pole terms for the filtered test

Let $a=2.99$, $R=3.32\cdot10^{10}$. Approximate $x\mapsto e^{iazx}$ on $[-1,1]$ only for the arguments needed here, namely real $|z|\le R$ and $z=\pm i/2$. In the Laurent expansion of $\exp(iaz(w+w^{-1})/2)$, the coefficients with indices $j,-j$ are equal. For real $z$, bounding on $|w|=e^{0.1}$ bounds the coefficient at $j\ge0$ by $\exp(aR\sinh(0.1)-0.1j)$. The same estimate holds at the two imaginary arguments since $\cosh(0.1)/2<R\sinh(0.1)$. Pairing powers on the unit circle, the truncation $|j|<M$ becomes a polynomial of degree less than $M$ in $x=\cos\theta$. The uniform error is at most
$$
 \frac{2\exp(aR\sinh(0.1)-0.1M)}{1-e^{-0.1}}<e^{-10^7}.
$$
Indeed $aR<0.993M$ and $0.993\sinh(0.1)<0.0995$. All moments of $g$ below $M$ vanish since $G$ has that zero at the origin. Integrating the approximation at $x=u/a$ against $g(u)$ gives $|G(z)|\le\sqrt{5.98E}\,e^{-10^7}$ at these arguments.

For clarity a sharper digamma estimate than (8) follows by replacing the sum in the digamma limit by the integral starting at zero. The absolute error is bounded by the integral of the modulus of the derivative of $(x+1/4+it/2)^{-1}$, at most $\min(4,\pi/|t|)$. Thus $\mathcal D\ge-7$ everywhere and $\mathcal D(t)\ge\log(|t|/(2\pi))-\pi/|t|>22.38$ for $|t|\ge R$. By Plancherel, with the low-frequency mass and the two pole samples bounded above, the combined gamma and pole terms exceed $22.379 E$ for nonzero $g$.

### 8.4. The prime translations and their certificates

The remaining cost is the quadratic form of the symmetric shift operator
$$
 (T_b v)(x)=\sum_{2\le l\le e^b}\frac{\Lambda(l)}{\sqrt l}
              \big(v(x+\log l)+v(x-\log l)\big)
$$
on the interval of length $b=5.98$, with zero extension. Here the factor $1/(2\pi)$ in (7) cancels the Fourier transform factor in the autocorrelation. We prove $\|T_b\|\le22.351106$.

Divide the interval into 2,048 equal cells. Put $Z=10^{14}$. For each prime power $l=q^r<e^b$ use $k_l=\lfloor2048\log l/b\rfloor$ and an integer upper bound $w_l\ge Z\log(q)/\sqrt l$. For a positive cell vector $v$, extended by zero, set
$$
 y_i(v)=\sum_l w_l\big(\max(v_{i+k_l},v_{i+k_l+1})
                      +\max(v_{i-k_l},v_{i-k_l-1})\big).
$$
Each translated point lands in one of the two indicated cells or outside. Start with $v_i=Z$ and perform 24 simultaneous replacements $v_i\gets v_i+\lfloor y_i/(20Z)\rfloor$. Only the final inequalities matter. The largest $y_i/(Zv_i)$, rounded upward to six decimals, is $22.351106$. Hence $T_b v\le22.351106\,v$ almost everywhere. Symmetry and $2|u(x)u(y)|\le |u(x)|^2v(y)/v(x)+|u(y)|^2v(x)/v(y)$ give the claimed norm bound for arbitrary complex inputs.

The reproducible integer computation is in [run.py](run.py). It checks all powers through 512, with $\log513>b$. For each logarithm it separates powers of two and sums 32 positive terms of $2\operatorname{arctanh}(r)$, $0\le r\le1/3$, bounding the remaining terms by $2r^{65}/(65(1-r^2))$. Both endpoints must certify the shift index. It takes the ceiling of $Z^2$ times the upper endpoint for $\log q$ divided by $\lfloor Z\sqrt l\rfloor$. The last 2,048 ratios are grouped in 86 blocks of at most 24, the portable runtime's dimension limit. In each block the Encabulator minimizes minus the weighted average of the ratios over probability vectors. The primal and dual certificates, replayed against independent goals, bound every row. The conversion from shifts to rational coefficients is separately checked by the Python calculation.

It follows that $W(g,g)>0.027E$ for nonzero $g$. Equation (13) and the lower bound on $E$ prove (11). The argument applies directly to the zero-extended Fourier tests, or by smoothing with the strict support slack above. The inequality passes by continuity to the form domain obtained by closure of these smooth tests in the log-weighted Fourier norm.


## 9. What raising the height can buy

The dependence on the height can be quantified. For every fixed $\epsilon>0$ and all sufficiently large $T$, verification up to $T$ implies strict positivity for every nonzero compact smooth test of support length
$$
 L\le 2\log\log T-\epsilon.                                       \tag{14}
$$
This implication alone cannot be iterated. The premise about $T$ would be needed anew.

To prove it, the prime number theorem in the form $\psi(X)=\sum_{l\le X}\Lambda(l)\sim X$ gives
$$
 \|T_b\|=(1+o(1))e^{b/2}\qquad(b\longrightarrow\infty).
$$
For the upper bound take $v(x)=e^{-x/2}+e^{-(b-x)/2}$ on $[0,b]$. Applying $T_b$ to the first summand gives
$$
 e^{-x/2}\left(\psi(e^x)+\sum_{l\le e^{b-x}}\Lambda(l)/l\right).
$$
The second contribution in parentheses is $O(1+b)$ by partial summation. Given any $\eta>0$, use $\psi(e^x)\le(1+\eta)e^x+C_\eta$ and add the reflected bound. Since $e^{x/2}+e^{(b-x)/2}=e^{b/2}v(x)$, Schur's test gives the upper asymptotic. For the lower bound pair the first exponential with the reflected one, each of norm at most one. Just the backward translations give
$$
 e^{-b/2}\sum_{l\le e^b}\Lambda(l)(b-\log l)
 =e^{-b/2}\int_1^{e^b}\psi(u)\frac{du}{u}\sim e^{b/2}.
$$

Use §8 with $\delta=1.6/T$, $p=\lfloor T/\log T\rfloor$ and $n=p-\lceil(\log T)^2\rceil$. Take $b=2\log\log T-\epsilon+4p\delta$. The error factor in (12) is now $O(\exp(-c(\log T)^2))$ for some $c>0$, before the factor $(T/|\Re z|)^2$. This absorbs the loss $O(T^2 b e^{b/2})$ in (13). In §8.3 take $a=b/2$ and $R=M/b$ so $aR=M/2$. The approximation error decays exponentially in $M$, even after multiplying by $bR$. Thus the gamma and pole terms together give at least $(\log T-o(\log T))E$. The prime cost is at most $(e^{-\epsilon/2}+o(1))(\log T)E$. This proves (14) since $\Phi F$ cannot vanish identically for nonzero $f$.

The asymptotic norm calculation shows why the absolute operator bound is costly. It captures the actual size of unrestricted prime translations, including vectors that need not occur as filtered tests. Improving the tradeoff calls for information about those tests or about cancellation between channels.

## 10. The missing unbounded step

Sections 1–7 cover large finite-dimensional spaces. The pole allowance there grows like $4e^{L/2}/(B-1/2)$, whereas the gamma lower estimate grows only logarithmically in $B$. Raising $A$ arbitrarily to increase $B$ loses (6). Section 8 removes the dimension cutoff at short lengths. Section 9 still uses finite-height verification.

On the [project's spectral criterion](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/linkup/Matrix.md), it would suffice to prove positive definiteness for $K=\lfloor L/4\rfloor$ at arbitrarily large $L$. Section 7 and the long row reach $L=40$ for that family. None of the estimates here proves this assertion at unbounded lengths. The independent spectral upper and RH remain open in this work.
