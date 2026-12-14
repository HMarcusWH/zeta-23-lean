# A finite signed test using only values to the right of absolute convergence

**Decision.** The direct finite solve on a small grid can lose the desired inequality. We can replace it by a certified scalar sum using $O(L^{9/8})$ nonnegative frequency nodes shared by all the early derivatives. The approximation error tends to zero without any zero hypothesis. The sum still needs a signed estimate. We ran this method on the actual analytic transfer function at ten lengths. It does not enumerate primes, use a zero table, or assume a prime discrepancy upper.

## 1. Statement

Use $L\to\infty$, $K=\lfloor L/\log L\rfloor$, $J=\lceil\sqrt L\rceil-1$, $b=\lceil\log L\rceil$, $T=4bL$ and
$$
 \sigma=\tfrac12+1/b,\quad \sigma_0=\tfrac12+1/(2b),\quad
 w_k=\sigma+2\pi i k/T,\quad s=1/2+w,\quad F(w)=\frac{s-1}s\zeta(s).
$$
On this line $C(w)=-F'(w)/F(w)$ has no singularities by absolute convergence of the Euler product. Define
$$
 \Omega=2\pi K/L,\quad M=(2K)!(\pi/L)^{2K},\quad
 A(w)=\frac{M(w^2-1/4)}{w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)}.
$$
For $R>\max(2,\sqrt 2\,\Omega)$ choose $N\ge RT/(2\pi)$. Write
$$
 S_j=\frac1T\sum_{|k|\le N}
 C(w_k)(-w_k^2)^j A(w_k)^2\big(e^{w_k L}+e^{-w_k L}-2\big).       \tag{1}
$$
This is real by conjugation. With the [physical source notation](../source/Source.md), $Z_j=\langle f_j,C f_j\rangle$ and $0\le j\le J$, the following is an absolute error bound, $\nu=4K-2J-2>1$:
$$
 |S_j-Z_j|\le
 16b^2\|f_j\|^2\,\frac{e^{-(2-\sigma_0)L}}{1-e^{-2L}}
 +\frac{64b^2}{\nu-1}e^{\sigma L} M^2 R^{1-\nu}
   (1-\Omega^2/R^2)^{-2K}.                                      \tag{2}
$$
It applies also at $L=49/4$ with $J=4$ and the same $K,b$ formulas.

Take $R=12L^{1/8}/\log L$ and $N=\lceil RT/(2\pi)\rceil$ for sufficiently large $L$. Then $N=O(L^{9/8})$ and (2) is $o(1)$ uniformly in $j$. For any fixed $0<\eta<1/2$, let $V_L$ be the $(1+\lfloor L^{1/2-\eta}\rfloor)$-th largest of $\max(0,S_j)$ over these orders. The [one-sided lemma](../Scalar.md) gives
$$
 \lim_{L\to\infty}\frac{\log(1+V_L)}{L}
 =\sup_\rho|\Re\rho-1/2|.                                      \tag{3}
$$
In particular $\eta=1/4$ and $L=n^2$ suffice. This limit identifies the remaining upper as a question about a fully specified finite sum varying with $L$. No rate-zero assertion is implicit in this formulation.

## 2. Proof of the error bound

The Laplace transform of $f_j$ at $w$ is $\Psi_j(w)=w^j(1-e^{-wL})A(w)$ by [Orders §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md). Thus the summand before $1/T$ equals $C(w)\Psi_j(w)\Psi_j(-w)$. Extend $f=f_j$ by zero and take the causal convolution on the half-line. For $D(x)=\int f(t)(Cf)(t+x)\,dt$, the bilateral transform of $D$ is this product. In particular $D(0)=Z_j$ and $D(x)=0$ for $x<-L$.

The measures representing $C$ have weighted total variation at most $4b^2$ at $\sigma$ and $16b^2$ at $\sigma_0$ by [Transfer §2](../Transfer.md). Equivalently, on the second line the convolution satisfies $\|e^{-\sigma_0 t}Cf\|_2\le16b^2\|e^{-\sigma_0 t} f\|_2$. Hence
$$
 |D(x)|\le 16 b^2 e^{\sigma_0(x+L)}\|f\|^2.
$$
Periodize $e^{-\sigma x}D(x)$ with period $T$. The translates converge uniformly on compact sets by the bound just proved and the left support cutoff. The function is continuous by translation continuity in local $L^2$, and the Fourier coefficients are absolutely summable by the next bound. Its Fourier series at zero therefore gives the infinite version of (1). The terms at negative multiples of $T$ vanish. The positive multiples cost at most the first term of (2) by $(\sigma-\sigma_0)T=2L$.

For $|t|>R$, $w=\sigma+it$, we have
$$
 |A(w)|\le (1+1/(4R^2))M |w|^{1-2K}(1-\Omega^2/R^2)^{-K}.
$$
The exponential factor is at most $4e^{\sigma L}$. Bound $|w|^{2j+2-4K}\le|t|^{-\nu}$, and sum the decreasing function on the two tails by its integral from $R$ with spacing $2\pi/T$. This gives the second term with room in the constant 64.

For the asymptotic choice of $R$, the first term tends to zero since $\|f_j\|^2=O(L)$ eventually. Stirling gives $\log M=2K\log(2\pi K/(eL))+O(\log K)$. The logarithm of the second term is at most
$$
 \left[1+4\log\left(\frac{2\pi}{12e}\right)+o(1)\right]K ,
$$
since $L/b\le K+1$, $(K/2)\log L=L/2+O(\log L)$, $J\log R=o(K)$ and $\Omega/R=o(1)$. The coefficient is negative.

## 3. From the signed sum to the original energy

The true identity is $u_j=\langle f_j,(G+2E)f_j\rangle-2Z_j$. Here $E$ has positive Fourier multiplier $(1/4+t^2)^{-1}$. The archimedean multiplier is $D_\Gamma(t)=\Re\psi(1/4+it/2)-\log\pi\ge-7$. Indeed the digamma series has its minimum real part at $t=0$, and $\psi(1/4)=\psi(5/4)-4\ge-\gamma_{\rm E}-4$. It is $O(1+\log(2+|t|))$ in absolute value. Parseval and $\|f\|^2+\|f'\|^2=O(L)$ eventually thus give an $O(L)$ bound for the full first term. Under RH all $u_j\ge0$, so $V_L=O(L)$. If a zero is off the line, the one-sided lemma gives at least $L^{1/2-o(1)}$ exponentially negative energies at rate $\Delta$. The absolute upper in that lemma bounds all the magnitudes by $e^{\Delta L+o(L)}$. This proves (3).

A useful stress test is to change only the real value of $C(w_0)$. Its coefficient in (1) has magnitude $e^{L/2+o(L)}$ uniformly in these orders, by Stirling and the product for $A(\sigma)$. Its sign alternates with $j$. An independent uncertainty of size $e^{-o(L)}$ in that entry would have exponential effect on the sums. Uniform sign control needs either coupled information or correspondingly accurate data. This observation concerns perturbations of the sampling inputs, not an alternative zeta function.

## 4. Numerical enclosure

[Sample code](sample.py) uses complex disks with integer real part, imaginary part and nonnegative radius, all scaled by $S=10^{\text{digits}}$. Integer multiplication, reciprocal and division round the center down in each component and enlarge the radius by at least the two-coordinate rounding distance. For a disk of center norm $v$ and radius $r<v$, the image under inversion lies within $r/[v(v-r)]$ of the inverse center. The integer calculation uses a lower bound for $v$ in this denominator. All precision guards are active also in optimized Python.

* The program encloses $\pi$ by Machin's formula and alternating arctangent series. Logarithms use binary reduction and twice the atanh series with argument at most $1/3$. Fixed-point power errors are at most $9/8$ units since the recurrence contracts by at most $1/9$. When the stored power reaches zero the remaining doubled tail is below three units. Exponentials use scaling to a disk inside the unit disk, a Taylor polynomial with omitted factorial at least $4S$, then repeated squaring.
* Evaluate $\eta(s)=(1-2^{1-s})\zeta(s)$ and its derivative at $\Re s=1+1/b$ using the [Euler acceleration in Strict §5](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Strict.md). For $x=\Re s\in[1,3/2]$, $|\Im s|\le Y$ and $D$ terms, the Mellin remainder and its derivative are each bounded by $(20+2Y)2^{3Y-D}$. In detail, the [gamma product](https://dlmf.nist.gov/5.8#E3) bounds $\Gamma(x)/|\Gamma(s)|$ by its value at real part $1/2$, which is $\sqrt{\cosh(\pi\Im s)}\le2^{3Y}$. Differentiating the integral inserts $\log t$ with absolute numerator at most $2^{-D}(1+\Gamma(5/2))<3\cdot2^{-D}$. Use $\Gamma(x)\ge2/(3e)$ from $0<t<1$ and $|\psi(s)|\le\gamma_{\rm E}+\zeta(2)|s-1|\le2+2Y$ from the digamma series. The code checks that the result costs less than one unit.
* For each $n$ in the Euler series, the unit phase advances by $e^{-2\pi i\log n/T}$. If its radius is $r/S$ and the initial weighted term has error $e_0/S$, each subsequent error in units obeys $e_{k+1}\le(1+r/S)e_k+r+2$. The guard $Nr/S\le1/2$ bounds all these errors by $2(e_0+N(r+2))$. For the derivative the additional log uncertainty is multiplied by a true term of modulus at most one. Sum absolute error allowances before dividing. With $q=2^{1-s}$ the code uses $C(w)=-\eta'(s)/\eta(s)+q\log2/(1-q)-1/(w^2-1/4)$.
* The finite run chooses $R$ by (2), and uses a common upper for all the orders. The second term uses the requested tail tolerance. The alias allowance is added separately. The sampling grid uses the least upper integer from a lower enclosure of its spacing. All five calibration intervals contain the tighter [source cells](../source/source.txt) at $49/4$. The $O(L^{9/8})$ statement counts nodes, not bit operations. The Python run has finite precision and resource guards and is not a uniform complexity proof.

## 5. What the Encabulator replays

For each of the nine square lengths the executable [upper.py](upper.py) bounds $-u_j/L$ by $(7\|f_j\|^2+2 Z_j^{\rm upper})/L$. It computes the norm by squared binomial Fourier coefficients with $\pi$ rounded up to $22/7$, rounds each final upper up to a multiple of $10^{-18}$, and asks for the maximum over probability weights on the orders. The optimum is the largest of the coefficients. An independent goal is fixed before the planner sees the rational LP. The Node and two Python configurations check the proof and reject the changed target. They verify the finite optimization, while the equations above justify its inputs.

Every one of 88 probes satisfies $u_j\ge-3L/8$ on the tested squares. The worst upper on $-u_j/L$ is at most $0.3661417$. These are nine lengths, not an interval or a proof of (3) with zero limit. The earlier finite [strict estimate](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Strict.md) is stronger on sign and uses a verified zero height. The calculation here is an independent test of the signed method using no verification height.
