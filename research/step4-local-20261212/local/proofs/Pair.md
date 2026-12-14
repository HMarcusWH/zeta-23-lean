# Positive definiteness through seventeen billion

For the specific $g_n$ of the [shrinking interval theorem](Shell.md), the following is a finite-range bound **for both eigenvalues**, independent of the retained arithmetic and of the explicit density preprint. The integer $n$ here is a log aperture parameter, distinct from a zero height or a prime cutoff.

For every integer $10\le n\le17\,000\,000\,000$ and **every real** $10\le t\le n+1$,
$$
 \boxed{Q(g_n)-|W(\tau_tg_n,g_n)|>10^{-24}.} \tag{1}
$$
In particular all tests of that chapter pass throughout the stated range. The proof uses two well-separated low zeros, the published verification to height $3\cdot10^{12}$ and analytic bounds beyond that height. It is not a brute-force calculation for billions of inputs. Above the range the estimate below for unknown high sites loses its exponential saving. The variable $n$ changes the test function, so (1) does not give a new zero verification height.

## 1. Two frequencies cannot simultaneously align

Let $\gamma_1,\gamma_2$ be positive ordinates of two line zeros in the intervals of radius $10^{-30}$ around
$$
 14.1347251417346937904572519835625,\quad
 21.0220396387715549926284795938969 .
$$
The accompanying verification brackets both by the functional equation and Euler–Maclaurin. It also checks with rational arithmetic that
$$
 \left|\gamma_2/\gamma_1-p/q\right|<1/q^2,\qquad
 p=1353620979365,\qquad q=910142917537,\qquad \gcd(p,q)=1.
$$
Write $\|\cdot\|$ for distance to the nearest integer. If both $\|t\gamma_i/\pi\|<10^{-13}$, the nearest integer $j$ to $t\gamma_1/\pi$ satisfies $1\le j<q/10$ and $\|j\gamma_2/\gamma_1\|<3\cdot10^{-13}$. But rational approximation gives the lower bound $1/q-j/q^2>0.9/q$, a contradiction. At least one of the two therefore satisfies
$$
 1-|\cos(t\gamma_i)|\ge 2\cdot 10^{-26}.
$$
Here $1-\cos(\pi u)=2\sin^2(\pi u/2)\ge2u^2$ for $0\le u\le1/2$.

## 2. Line contribution

For $\gamma\le22$ the transform $P_n(i\gamma)$ of the symmetric probability law of the previous chapter satisfies
$$
 P_n(i\gamma)\ge 1-\frac{\gamma^2a^2}{6n}\left(1+\frac1{3n}\right)>1/2,
$$
using variance additivity, the cosine lower bound, $a<0.225$ and $n\ge10$. By [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) every site through $H_0=3\cdot10^{12}$ contributes in pairs to $Q(g_n)\pm Z_n(t)$ as
$$
 2m_\gamma (\gamma^2+1/4)^2 P_n(i\gamma)^2 (1\pm\cos(\gamma t)).
$$
All these quantities are nonnegative. For each of the two signs just the pair singled out in §1 contributes at least $10^{-22}$ since $\gamma_i>10$.

## 3. The whole high tail

Use $|w^2-1/4|^2\le2\gamma^4$ beyond $H_0$, the uniform factors in [Shell §3](Shell.md) and $\sum_w m_w/\gamma^2<0.11$ from [Sphere §2](Sphere.md). Since $6-2n<0$, the absolute cost of the high sites in either eigenvalue is at most
$$
 0.44 e^{2r+(n+1)/2}H_0^6
       \left(\frac{n}{aH_0}\right)^{2n}
 \le4 H_0^6 e^{n/2}\left(\frac{n}{aH_0}\right)^{2n}.
$$
The ratio is increasing in $n$. Up to $10^4$ it is below $10^{-7}$, and up to $17\cdot10^9$ it is below $3/4$. In the first range the bound is at most $4H_0^6 e^5 10^{-140}<10^{-59}$ by taking $n=10$ in the decreasing expression. In the second range with $n\ge10^4$ use $(3/4)^2e^{1/2}<e^{-0.07}$ to obtain $4H_0^6 e^{-700}<10^{-59}$. Subtracting proves (1).

## 4. Checking the constants

Run the supplied self-contained Python file **verify_pair.py** with ordinary Python 3.11 or later. It repeats [Sphere §4](Sphere.md) at higher precision for the two proposed brackets. The integers used for ordinates are in units of $10^{-31}$. The trigonometric grid is $10^{-68}$, the log precision 95 digits, the Taylor degree 95. The upper bound on the magnitude of the rising factorial is $48^{40}$ as $t<22$. The Machin alternating sums bound the period error by one grid unit. The accumulated angle error is below $10^3$ units, and each Taylor recurrence has propagation factor at most $e^4$ as before. With the constant bound 44 on the terminal multiplier, the $400$ terms and the Euler–Maclaurin remainder, the endpoint component error is less than $10^{-53}$ as used in the test. The negative dot products force line zeros without any simplicity assumption. The exponential inequalities for the range and the tails use a positive rational Taylor sum and twice the first omitted term as a remainder bound, valid for the displayed nonnegative arguments below 24.

The lower bound concerns exactly two translates at a time. Three or more simultaneous translates would require control of an entire Gram matrix.
