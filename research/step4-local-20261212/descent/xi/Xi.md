# Enclosures of the completed logarithmic derivative

The source uses only integer and rational arithmetic, the classical Euler–Maclaurin formula and elementary convergent series. It does not read a zero list or use a sign condition on any coefficient.

## Table contract

Put
$$
 \xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
 F(s)=\frac{\xi'(s)}{\xi(s)},\qquad
 h_j(\tau)=[z^j]F\!\left(\frac32+i\tau+\frac{2z}{1-z}\right).
$$
The derivative is with respect to $s$. The argument equals $1/2+(1+z)/(1-z)+i\tau$.

| Table | Indices | Center shift | Unit |
|---|---:|---|---:|
| [xi.json](xi.json) | $1\le n\le64$ | $m=\lceil\sqrt n\rceil$, $\tau=1/m$ | $10^{-60}$ |
| [fixed.json](fixed.json) | $1\le n\le256$ | $m=0$ denotes $\tau=0$ | $10^{-90}$ |

Each row stores the index `n`, the center label `m`, the integer denominator `den` and three pairs of integers. A pair $[a,b]$ denotes the **closed** interval $[a/\mathrm{den}, b/\mathrm{den}]$. The fields `h_re` and `h_im` enclose the two components of $h_n(\tau)$. The field `h0_re` encloses $\Re h_0(\tau)$ **at that row's center**. All widths are one unit except the exact zero imaginary parts at $\tau=0$, which follow from real symmetry. Read the integers exactly. For example, use the lower endpoint of `h0_re` whenever a lower bound with positive multiplier is needed.

## Reproduction

Run `python3 -IB replay.py` from this directory. [The replay](replay.py) checks the schema, ordering, center matching and interval widths, then regenerates both tables byte for byte with [xi.py](xi.py). Each table is evaluated directly and via the functional equation at a different center. The latter replay uses optimized Python, a different truncation and extra precision. [The transcript](replay.txt) includes the data hashes.

| Evaluation | $N$ | $p$ | Binary precision $b$ |
|---|---:|---:|---:|
| Tilted | 192 | 96 | 832 |
| Tilted, reflected | 224 | 112 | 1024 |
| Fixed | 448 | 224 | 2048 |
| Fixed, reflected | 512 | 256 | 2304 |

These are finite source certificates. They impose no conditions on the omitted higher coefficients. A family of inequalities at unbounded orders would require an additional argument.

## 1. Analytic remainder bounds

For direct evaluation put $c=3/2+i\tau$. For the reflected check put $c=-1/2-i\tau$. Write $s=c+t$, $w=s/2$ and $Z=N+w$. Use the disk $|t|\le1/4$. There $|s|<3$, $\Re s\ge-3/4$ and $\Re w\ge-3/8$. The disk avoids $s=0,1$ and the poles of $\psi(s/2)$.

Write $B_j$ for Bernoulli numbers with $B_1=-1/2$. For the periodic Bernoulli polynomial the uniform bound is
$$
 \frac{\|\widetilde B_{2p}\|_\infty}{(2p)!}
 \le \frac{2\zeta(2p)}{(2\pi)^{2p}}\le\frac4{6^{2p}}.
$$
Indeed, the nonzero Fourier coefficients after division by $(2p)!$ are $-(2\pi i k)^{-2p}$ by integration by parts, and the mean vanishes. The series converges absolutely for $p\ge1$, and $\sum_{k\ge1} k^{-2p}\le2$ by integral comparison.

With $(s)_j=s(s+1)\cdots(s+j-1)$, Euler–Maclaurin gives
$$
 \zeta(s)=\sum_{d=1}^{N-1}d^{-s}
 +N^{-s}\left(\frac N{s-1}+\frac12+
 \sum_{r=1}^p\frac{B_{2r}}{(2r)!}\frac{(s)_{2r-1}}{N^{2r-1}}\right)+R_\zeta(s).
$$
The remainder is the integral of $-\widetilde B_{2p}(x)(s)_{2p}x^{-s-2p}/(2p)!$ over $x\ge N$. This identity initially holds for $\Re s>1$ and continues meromorphically to $\Re s>1-2p$ by absolute convergence of the remainder there. On both disks,
$$
 |(s)_{2p}|\le (2p+2)!/2,\qquad
 \int_N^\infty x^{-\Re s-2p}dx\le4N^{2-2p}.
$$
Thus the code uses $|R_\zeta|\le8N^2(2p+2)!/(6N)^{2p}$.

For the digamma function, use the recurrence and the positive-half-plane expansion
$$
 \psi(w)=-\sum_{d=0}^{N-1}\frac1{w+d}+\log Z-\frac1{2Z}
 -\sum_{r=1}^p\frac{B_{2r}}{2r Z^{2r}}+R_\psi(w).
$$
Apply Euler–Maclaurin to the sum in $\psi(Z)=\lim_{M\to\infty}(\log M-\sum_{k=0}^{M-1}(Z+k)^{-1})$. The derivative of order $2p$ of the summand as a function of $k$ equals $(2p)!(Z+k)^{-2p-1}$. As $\Re Z>N-1$, this gives
$$
 |R_\psi(w)|\le \frac{4(2p)!}{6^{2p}}\int_0^\infty(N-1+x)^{-2p-1}dx
 =\frac{4(2p-1)!}{(6(N-1))^{2p}}.
$$
Both remainder integrals define analytic functions of $t$ in a neighborhood of the disk. If the displayed uniform bound is $M$, Cauchy's estimate permits an error $4^k M$ in the modulus of its Taylor coefficient of degree $k$. The code doubles this for a bound in the sum of absolute real and imaginary parts. Cauchy's estimate is applied only to these analytic remainders. There is no assumption about the absence of zeros on a larger disk.

## 2. Finite Taylor algebra

All arrays contain ordinary Taylor coefficients in $t$, including factorial denominators. In `zeta_jet`, multiply successively by $(s+\ell-1)/N$ for the scaled rising factorials. In `digamma_jet`, start at $Z^{-1}$ and replace $v$ by $\ell v/Z$ at step $\ell$. This yields $\ell!/Z^{\ell+1}$, so for odd $\ell=2r-1$ the multiplier $-B_{2r}/(2r)!$ gives the required correction. The nonconstant coefficient of $\log Z$ at order $k$ is $[t^{k-1}]Z^{-1}/(2k)$.

Use
$$
 F(s)=\frac1s+\frac1{s-1}+\frac{\psi(s/2)-\log\pi}{2}+\frac{\zeta'(s)}{\zeta(s)}.
$$
For $a_k=[t^k]\zeta(c+t)$, the coefficients $d_k$ of $\zeta'/\zeta$ satisfy
$$
 d_k=\frac{(k+1)a_{k+1}-\sum_{j=0}^{k-1}d_j a_{k-j}}{a_0}.
$$
The enclosing ball for $a_0$ must exclude zero by the explicit inversion check. One extra coefficient of zeta is computed. Higher Taylor terms cannot affect any coefficient used in the recurrences.

The reflected run uses $F(s)=-F(1-s)$ from the functional equation. Thus each reflected coefficient of degree $k$ is multiplied by $(-1)^{k+1}$ to recover the direct jet. If $H_k=[t^k]F(3/2+i\tau+t)$ then the final composition is exact,
$$
 h_0=H_0,\qquad h_n=\sum_{k=1}^n2^k\binom{n-1}{k-1}H_k.
$$
This follows by expanding $(2z/(1-z))^k$.

## 3. Integer arithmetic and elementary tails

Let $S=2^b$. A triple $(x,y,r)$ encloses all $z$ with $|S\Re z-x|+|S\Im z-y|\le r$. The sum norm is submultiplicative. For another triple $(u,v,t)$, the product radius before rounding is at most
$$
 ((|x|+|y|)t+(|u|+|v|+t)r)/S.
$$
The code floors both center coordinates and adds three to the floor of this radius. This covers the fractional radius and both rounding errors. Rational scaling rounds the radius up and adds two for the coordinates. Addition and integer scaling are exact on the scaled centers.

For inversion let $h=\max(|x|,|y|)$. The check $h>r$ gives lower bounds $h/S$ on the center modulus and $(h-r)/S$ on the true modulus. The reciprocal difference identity then bounds the scaled sum-norm error by $2rS^2/(h(h-r))$. Two units cover rounding of the reciprocal center. Output uses integer floor and ceiling on the two ends of each projected interval.

The only transcendental constants and functions used by the direct computation have the following explicit error budgets.

* For $\pi$, Machin's identity $16\arctan(1/5)-4\arctan(1/239)$ uses two alternating series. Each included term costs at most one scaled unit for rounding. The first omitted term is at most one scaled unit.
* For $1\le a/b'\le2$, write $z=(a-b')/(a+b')$. Then $\log(a/b')=2\sum_{k\ge0}z^{2k+1}/(2k+1)$. Since $0\le z\le1/3$, the tail after $n=\lceil b/3\rceil$ terms is bounded by $3^{-2n}\le 1/S$. Use powers of two to reduce integer logarithms, and monotonicity at both rational endpoints for $\log(\pi/2)$.
* For $\log(1+c/(2N))$, check that the argument added to one has sum norm at most $1/128$. The tail after $n=\lceil b/7\rceil$ terms is at most $128^{-n}/127$.
* For $d^{-c}$, the sum norm of $-c\log(d)/16$ is checked to be at most one. Truncate the exponential at degree $n$ with $(n+1)!\ge2S$. The tail has sum norm at most $2/(n+1)!$. Four squarings restore the argument.

The checks use explicit exceptions, including under optimized Python. All transcendental tails enter before any subsequent arithmetic or composition.
