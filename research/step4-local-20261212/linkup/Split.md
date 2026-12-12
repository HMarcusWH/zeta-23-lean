# The exact residual between the two ramps

**What the unweighted result would buy.** The selected S1 and S2 families can be factored into the Encabulator criterion for zeta and one further prime comparison with zero main term. The comparison asks whether split primes in a fixed progression supply their share of an unrestricted sum. The usual regularization constants disappear. Neither estimate follows from the numerical cases.

## 1. Add the complementary class

Use $M=18480$, $N=\varphi(M)=3840$ and an allowed prime $d\equiv9239\bmod M$. Write $\eta=(\cdot/d)$. For any coefficient sequence $a(n)$ here, write $\sum a(n)n^{-s}=P/(s-1)+C+P+O(s-1)$ near one and define
$$
 R_a(x)=\sum_{n\le x}a(n)(1/n-1/x)-P\log x-C.
$$
Write $m_\zeta,U,V_d$ for the orders at a common nontrivial site $\rho$ of zeta, the product over characters modulo $M$, and the product over those characters twisted by $\eta$, respectively. Consider these profiles.

| Profile | $a(n)/\Lambda(n)$ on prime powers | $P$ | Zero weight |
|---|---|---:|---|
| Unrestricted | $1$ | 1 | $m_\zeta$ |
| Inert, normalized | $N\mathbf1_{n\equiv1\bmod M}(1-\eta(n))$ | 1 | $U-V_d$ |
| Split, normalized | $N\mathbf1_{n\equiv1\bmod M}(1+\eta(n))$ | 1 | $U+V_d$ |
| Residual | $N\mathbf1_{n\equiv1\bmod M}(1+\eta(n))-1$ | 0 | $U-m_\zeta+V_d$ |

The first profile is the signed Encabulator ramp divided by $x$. The second is $N$ times the [actual weighted error](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean). The split profile is exactly the sum of the unrestricted and residual profiles **before** taking positive parts.

By character orthogonality the table follows from logarithmic derivatives. The principal character contributes $m_\zeta$ throughout the open strip. Thus the split and residual weights are nonnegative, even at shared sites and on the real axis. For each profile with weights $m(\rho)$ the formula is
$$
 R_a(x)=\sum_\rho\frac{m(\rho)}{\rho(1-\rho)}x^{\rho-1}
 +O_d((1+\log x)/x).
$$
This uses the fixed-character analytic inputs of [Continuation S12 §2](../advances/study/continuation/S12.md). Alternatively, the split profile is twice the normalized untwisted progression minus the inert profile. For the untwisted terms shift the primitive logarithmic derivatives with multiplier $x^{s-1}/(s(s-1))$ to $\Re s=-1/2$. The pole at 1 supplies the center and the possible double pole at zero costs the displayed error. The functional equation bounds the new integral by $O_d(x^{-3/2})$. Removed Euler factors are geometric prime-power sequences whose centered tails cost $O_d((1+\log x)/x)$. The unit-band zero count gives absolute summability.

## 2. A finite local comparison

For $1\le v\le2$ put $w(v)=2-2/v$, for $2<v\le4$ put $w(v)=4/v-1$, and set it to zero elsewhere. Use only primes in $(x,4x]$. Set
$$
 D_d(x)=\frac{1}{2x}\left(
   \sum_{x<p\le4x}(\log p)w(p/x)
   -7680\!\!\!\sum_{\substack{x<p\le4x\\p\equiv1\bmod M,\ \eta(p)=1}}
      (\log p)w(p/x)\right).
$$
The coefficient 7680 includes both the progression and splitting densities. For any row of the table,
$$
 3R_a(2x)-R_a(x)-2R_a(4x)
 =P\log 2-\frac1{2x}\sum_{x<n\le4x} a(n)w(n/x).
$$
The identity follows by inserting the ramp. The constant and all terms from $n\le x$ cancel. Deleting powers of exponent at least two costs $O_M(x^{-1/2})$ by Chebyshev's bound on squares and the smaller higher-power contribution. The prime $d$ is outside the progression. Hence $D_d$ is the residual transform up to this error. Replacing the first sum divided by $2x$ by $\log2$ gives the split version $D_d^{\mathrm{split}}$. In either case
$$
 D(e^t)=\sum_\rho c_\rho e^{(\rho-1)t}+O_d(e^{-t/2}),\qquad
 c_\rho=\frac{m(\rho)(1-2^{\rho-1})(2^\rho-1)}{\rho(1-\rho)}. \tag{1}
$$
Neither factor vanishes in the open strip. The coefficient is strictly positive at every contributing real site. The signed difference of prime sums must be formed before taking its positive part.

## 3. Exact power-window criteria

Fix $1/2<b<1$. For either $D$ write $Y=2^{2j}$, $B=2^{3j}$. Each of the next two tests, at **arbitrarily large** $j$ and with a fixed constant, is equivalent to absence of contributing sites to the right of $b$.
$$
 \int_Y^B [D(x)]_+\,\frac{dx}{x}\ll_{b,d}Y^{b-1},
 \qquad
 \int_Y^B [D(x)]_+^2\,dx\ll_{b,d}B^{2b-1}. \tag{2}
$$
Sufficiency of the zero exclusion for both bounds follows directly from (1). Here is a proof of necessity which also gives an alternative finite test. Put $v=\log Y$, fix $1<c<3/2$, and average $D(e^t)$ over $v\le t\le3v/2$ against the Gaussian density
$$
 K_{r,s}(t)=\sqrt{\frac{r}{4\pi T}}
 \exp\!\left(-\frac{r(t-T-s)^2}{4T}\right),\qquad T=cv .
$$
Write $G_{r,s}$ for the integral, without renormalizing after restriction. Take $0\le s\le L_j$ with $L_j\to\infty$ arbitrarily slowly and $L_j=o(v)$. The first bound in (2) gives $G_{r,s}\ll_{r,b,d} e^{(b-1)v}$. The second by Cauchy–Schwarz gives
$$
 G_{r,s}\ll_{r,b,d} \exp\left((b-1/2)3v/2-(T+s)/2+T/(4r)\right)
$$
by integrating $K_{r,s}^2 e^{-t}$ on the full real line.

Suppose a site with $\Re\rho=\beta>b$ exists. Choose $c$ close to 1 in the first case, close to $3/2$ in the second. The respective upper exponential rates per $T$, in the limit $r\to\infty$, are $(b-1)/c$ and $(b-1/2)3/(2c)-1/2$. Choose $c$ so the applicable rate is strictly below $\beta-1$. Then fix $r$ sufficiently large. Integrating each exponential in (1) on the full line gives
$$
 \sum_\rho c_\rho\exp\left((\rho-1)(T+s)+(\rho-1)^2T/r\right).
$$
The omitted tails cost $O_d(e^{-2T})$ for large enough fixed $r$. Indeed completing the square in the modulus shifts the Gaussian center by $2(\Re\rho-1)T/r$, still a fixed fraction of $T$ away from both ends, and $\sum|c_\rho|<\infty$. The remainder in (1) costs $O_d(e^{-(T+s)/2+T/(4r)})$.

The maximum of $\lambda_r(\rho)=\Re(\rho-1+(\rho-1)^2/r)$ is attained by finitely many sites, with a gap to the rest since it tends to $-\infty$ with ordinate. For large $r$ it exceeds both the applicable upper rate and the remainder rate by the chosen site. Among maximizers retain the greatest real part. This leaves one real site or one conjugate pair because $\lambda_r$ determines the squared ordinate at fixed real part. For $s=L_j-O(1)$ all other terms are negligible relative to the retained amplitude, by the gap or by the real-part difference times $s$. A real site is positive. For a conjugate pair choose $s$ in the last full period of the cosine so it is positive with at least half the maximal amplitude. This also works on a mesh tending to zero. Consequently $G_{r,s}$ exceeds the alleged upper at every sufficiently large $j$, contradicting even a sparse cofinal sequence. At $b=1/2$ the same argument works with energy $O(j)$ since the polynomial factor has zero exponential rate.

**Finite alternative.** Fix $c=5/4$. For an integer $l=l_j\to\infty$, $l=o(j)$, take integer $1\le r\le l$ and $s=k/l$ for $0\le k\le l^2$. If $\Theta$ is the supremum of contributing real parts with baseline $1/2$, then
$$
 \lim_{j\to\infty}\frac1T\log\left(1+
 \max_{r,s}e^{(T+s)/2-T/(4r)}[G_{r,s}]_+\right)=\Theta-\tfrac12 .
$$
Indeed the pointwise upper in (1) integrated against the density gives the upper rate uniformly since $(1-\Theta)^2\le1/4$. For any site strictly right of the line use the preceding dominant-term proof with any sufficiently large fixed $r$, then let $r$ increase and take the supremum. These are $l(l^2+1)$ smoothed numbers over the window. Each uses finitely many primes through $4B$ and elementary Gaussian integrals on each linear piece in $1/x$. The number of primes is still large.

## 4. Which implication reaches the original targets?

For each $b$ on a sequence decreasing to $1/2$, require some allowed $d$ satisfying either test in (2) for the split profile. Equivalently, impose the Encabulator criterion at the critical line and the corresponding residual requirement, with separate windows allowed. Indeed $U+V_d=m_\zeta+(U-m_\zeta+V_d)$ with both summands nonnegative. This step uses separate spectral exclusions. There is no positive-part subtraction rule.

This split requirement is equivalent to the full selected S1 and S2 families.

* Given the split exclusion, choose $b$ strictly below the requested avoidance and pointwise thresholds and with $3(b-1/2)$ below the requested energy exponent as applicable. Then $V_d=0$ to the right of $b$, which gives even closed-rectangle avoidance at the requested larger threshold. The inert row has $|R_a(x)|\ll_d x^{b-1}$, so division by $N$ and the strict margins supply both original targets.
* Conversely the full selected families imply $U=0$ to the right of $1/2$. If an untwisted site were there, choose avoidance covering it and a strictly smaller detection threshold. The signed-site criterion of [Continuation S12 §§4–6](../advances/study/continuation/S12.md) then contradicts its survival. For any $b>1/2$ request signed-site exclusion strictly below $b$ with real-axis avoidance, using that same criterion. Since $U$ is now absent on the right, $V_d$ vanishes there above $b$ for the selected prime. This proves the split condition.

For the population version replace existence at each tolerance by the project's CountRich condition. The forward transfer holds prime by prime. Conversely remove primes failing the fixed real-axis avoidance by the [power-saving exceptional set](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Weighted/S1/BadDensity.lean). The same removal at the height of any proposed untwisted right zero first forces untwisted GRH. A power-saving deletion preserves richness by starting with a smaller counting loss. The remaining primes give the split criterion as above.

The residual itself concerns the nonprincipal characters and twists. It does not disappear merely because the unweighted arithmetic is controlled. An independent proof of (2) for the split profile would resolve both at once. No such estimate is established here.
