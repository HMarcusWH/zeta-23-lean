# Strict positivity from three low zeros

## 1. Statement

Use the physical Weil pairing and functions of [Orders §§1–2](Orders.md). Thus $L$ is the support length in the logarithmic variable,
$$
 K=\lfloor L/\log L\rfloor,\quad
 g=(D^2-1/4)\sin^{2K}(\pi t/L),\quad u_j=W_L(D^j g,D^j g),\quad
 B_j=\begin{pmatrix}u_j&-u_{j+1}\\-u_{j+1}&u_{j+2}\end{pmatrix}.
$$
The following estimates are for the unnormalized physical vectors extended by zero from $[0,L]$. Put $M=(2K)!(\pi/L)^{2K}$.

**Theorem.** For every real $40\le L\le 10^{43}$, all $0\le j\le K-2$ satisfy
$$
 B_j \succeq \frac{M^2\,14^{2j}}{2\cdot10^{18}L^2\,26^{4K}}\,I_2.
 \tag{1}
$$
For $40\le L\le 10^{88}$ the same holds for $0\le j<\lceil\sqrt L\rceil$. Consequently all the indicated determinants are strictly positive. For $12\le L\le40$ strict positivity of all these pairs already follows from [Filter §§1–7](../../encabulator/filter/Filter.md) since $K\le10$ and the two derivative vectors are independent. Indeed their Fourier coefficients at the first two nonzero frequencies are nonzero and the second derivative has different multipliers there.

The finite zero height is still $H=3\cdot10^{12}$ from [Platt and Trudgian](https://arxiv.org/pdf/2004.09765#page=2). We also enclose three individual low ordinates to suppress simultaneous near cancellation. This strengthens the sign on part of the interval of [Orders §8](Orders.md), which gives the weaker tolerance $-1$ up to $10^{116}$. It leaves the large matrix and the unbounded spectral upper undecided.

## 2. Two phases survive at every length in the range

Write $\gamma_1,\gamma_2,\gamma_3$ for the ordinates certified in §5, in $(14,15),(21,22),(25,26)$ respectively. For any two of them with $i<j$ and $B=2^k$, $5\le k\le292$, the [replay](strict.py) checks a reduced rational $p/q$ satisfying
$$
 20B\le q\le 110000B,\qquad
 |r-p/q|\le q^{-2},\qquad r=\gamma_j/\gamma_i .
$$
It takes convergents of the rational centers and checks both endpoints of the full ratio interval by integer cross multiplication. The maximum ceiling of $q/B$ in these 864 checks is 105410. The proof uses only the verified inequalities.

For any $40\le L\le10^{88}$ choose $B\le L<2B$. Let $n,m$ be the nearest integers to $\gamma_i L/(2\pi),\gamma_j L/(2\pi)$. Then $0<n<9B<q/2$, so $|m-nr|\ge1/q-n/q^2>1/(220000B)$. If both phases obeyed $|1-e^{i\gamma L}|<1/(200000L)$, the inequality $|1-e^{2\pi i t}|\ge4\operatorname{dist}(t,\mathbb Z)$ would give $|m-nr|<(1+r)/(800000L)<3/(800000B)$, a contradiction. Thus at least two ordinates satisfy
$$
 |1-e^{i\gamma L}|\ge 1/(200000L)>1/(10^8 L).
 \tag{2}
$$

## 3. A positive contribution and its exact certificate

Use the factorization $F_g(w)=(1-e^{-wL})A(w)$, where
$$
 A(w)=\frac{M(w^2-1/4)}
 {w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)}.
$$
Since $2\pi K/L<2$, at either surviving ordinate we have
$|A(i\gamma)|\ge M\gamma^{1-2K}\ge M26^{-2K}$.
Its contribution to $B_j$ is the outer product of $(1,-\gamma^2)$ with itself times $\gamma^{2j}|F_g(i\gamma)|^2$. All sites up to height $H$ contribute positive semidefinite matrices.

For the surviving pair take $a<b$ to be the squares of their ordinates. Then $a,b\le676$ and $b-a\ge141$. Write $G$ for the sum of the unweighted outer products. The Encabulator verifies $G\succeq I_2/100$ via the positive first diagonal $199/100$ of the shifted matrix and the exact identity
$$
 \begin{aligned}
 \det(G-I_2/100)={}&(b-a-141)^2+282(b-a-141)\\
 &+(676^2-a^2)/100+(676^2-b^2)/100\\
 &+(10364^2+44^2+13^2)/10000 .
 \end{aligned}
$$
Here $282=16^2+5^2+1$. The sum through height $H$ therefore dominates $b_j I_2$ with $b_j=M^2\,14^{2j}26^{-4K}10^{-18}L^{-2}$.

## 4. Controlling all remaining sites

For $|\Im w|>H$, set $c=1-4/H^2$. We have
$|A(\pm w)|\le 2 M |w|^{1-2K}c^{-K}$ and $|(1-e^{-wL})(1-e^{wL})|\le4e^{L/2}$. The largest derivative exponent in an entry of $B_j$ is $2j+4$. Extract $|w|^{-2}$, apply $\sum_\rho |w|^{-2}<4$ as in Filter §4, and bound the matrix norm by twice the largest absolute entry. Since $8+2j-4K\le0$, the tail norm is bounded by
$$
 E_j=256 M^2 H^{8+2j-4K} e^{L/2} c^{-2K}.
$$
For $x=\log L$, the resulting ratio satisfies
$$
 \log(E_j/b_j)<283+2x+L/2-101.8K+52.2j.
 \tag{3}
$$
Indeed $4\log(H\sqrt c/26)>101.8$, $2\log(H/14)<52.2$, and $\log(256\cdot10^{18}H^8)<283$. All numerical margins in (3) and the length cutoffs can be checked with rational Taylor bounds as in the replay.

For $40\le L\le10^{43}$ we have $K\ge10$, $j\le K-2$, $L<x(K+1)$ and $x<99.1$.

* For $x\le30$ the right side of (3) is at most $283+60+15-104.4-34.6K<-1$.
* For $30\le x<99.1$ we have $K\ge10^{10}$ and it is at most $283+200+50-0.05K<-1$.

For $10^{43}\le L\le10^{88}$ take $j<\lceil\sqrt L\rceil$, so $j<\sqrt L$. Here $x<202.7$. Equation (3) is bounded above by
$$
 283+406+102+52.2\sqrt L-0.45K<-1.
$$
Indeed $K\ge L/203$ throughout this last interval and the comparison improves after division by $L$. There are enough indices already at $40$ since $L/\log L-\sqrt L>3$ there and increases thereafter. Hence $E_j<b_j/2$, proving (1).

## 5. Certifying the three ordinates

The centers in the program are approximate ordinates. No accuracy assumption on their origin is used. We show for each center $t$ that a zero lies within $10^{-194}$ of $s_0=1/2+it$. We work with $\eta(s)=(1-2^{1-s})\zeta(s)$.

For $\Re s>0$ the alternating Dirichlet series and partial summation give $|\eta(s)|\le |s|/\Re s$ since its partial coefficient sums are zero or one. In particular $|\eta|<120$ on the disk of radius $1/4$ about $s_0$. Cauchy's estimate bounds the remainder after the linear term for $|h|\le10^{-8}$ by $120(4|h|)^2/(1-4|h|)<2000|h|^2$ for $h\ne0$.

The following approximation on the center line uses $N=800$,
$$
 \eta_N(s)=\sum_{n=1}^N (-1)^{n-1}2^{-N}
 \left(\sum_{k=n}^N\binom Nk\right)n^{-s}.
$$
Expand $1/(1+e^{-v})$ geometrically in $(1-e^{-v})/2$ in the Mellin integral for $\eta$. The formula follows by the binomial theorem or induction, and the remainder is exactly
$$
 \frac1{\Gamma(s)}\int_0^\infty \frac{v^{s-1}e^{-v}}{1+e^{-v}}
 \left(\frac{1-e^{-v}}2\right)^N\,dv .
$$
The integral identity first holds for $\Re s>1$ by absolute convergence and then for $\Re s>0$ by continuation. By the [gamma reflection identity](https://dlmf.nist.gov/5.4#E4), the error for $s=1/2+iy$, $14<y<26$, is at most $2^{-N}\sqrt{\cosh(\pi y)}<10^{-220}$.

The integer evaluation described in §6 at $s_0$ and $s_0+i10^{-8}$ has error below $10^{-220}$ for each finite sum. For the computed values, the first has magnitude below $10^{-201}$ and their difference has magnitude greater than $10^{-9}$. The analytic errors and the Cauchy bound imply $|\eta(s_0)|<10^{-200}$ and $|\eta'(s_0)|>1/20$. On the circle of radius $10^{-194}$ the linear term $\eta'(s_0)(s-s_0)$ dominates the constant plus the remainder. Rouché's theorem supplies one zero inside. The factor $1-2^{1-s}$ has no zero there and the verified height puts the zeta zero on the line. This proves the claimed ordinate enclosures.

## 6. Integer error budget and replay

The fixed point unit is $u=10^{-240}$. All floors are signed mathematical floors. Each scaled integer division introduces absolute error at most $u$ in the represented value.

* For $n=2^m(1+t)/(1-t)$, $0\le t\le1/3$, sum the first 260 terms of $2\operatorname{atanh}(t)$ and add $m$ times the same sum for $1/3$. In the power recurrence the prior error is multiplied by at most $1/9$, so each power error is at most $9u/8$. The omitted geometric tail of each doubled series is below $u$. Since $m\le9$ the log error is below $20000u$.
* The scaled reciprocal square root is computed by integer square root with error below $u$. For the phase set $z=-y\log n/256$, whose computed value has error $<3000u$ and modulus at most one. For the computed argument the Taylor series of $\exp(iz)$ through degree 150 has tail below $u$. The complex term recurrence multiplies the preceding error by at most $1/k$ and adds at most $2u$, so each term error is at most $4u$. Including the argument error, the starting exponential has error below $4000u$.
* Complex squaring with both components floored takes an error $e<1$ relative to a unit-modulus target to at most $3e+2u$ in absolute distance. After eight squarings the error is below $10^8u$. Multiplying by the reciprocal square root and summing 800 terms with weights of absolute value at most one costs less than $10^{12}u$ in total, including the final floors. This is below $10^{-220}$.

Run the following command next to [strict.py](strict.py) with a clean checkout of [Encabulator e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) and a fresh output directory.

~~~sh
python3 -IB strict.py /absolute/path/to/Encabulator /fresh/output/path
~~~

The integer and rational guards use standard Python. The Node verifier checks the polynomial certificate in §3 and rejects eight altered versions. The analytic passage to every real length in the stated intervals is a paper proof. There is no unbounded sign certificate or new Lean admission.
