# Independent audit: signed residue mass on open right strips

**Date:** 2026-12-10. **Disposition:** DERIVED mathematical corollaries of the previously audited Jensen argument, finite zero verification, and density inputs. This note records an independent audit by the tail worker. It adds no Lean theorem, axiom, compilation claim, or admission.

**Reviewed delta:** the Jensen disks bound all zeros in an open right strip, not merely those on its left boundary. This strengthens the paper statements without changing either frozen Lean source. The actual new Lean tail roots remain boundary-only and retain their previously recorded uncompiled status.

## 1. Actual signed formula and domain

Put \(M=18480\), so \(\varphi(M)=3840\). For the actual original character family and a fixed allowed prime \(d\), retain

\[
 r_d(\rho)=\frac{U(\rho)-V_d(\rho)}
 {3840\,\rho(1-\rho)}.
\]

Here \(U\) sums the analytic zero orders of the untwisted characters and \(V_d\) those of the actual quadratic twists. Subtraction is signed, after passage from natural orders to the complex coefficient field. The equivalent occurrence convention uses untwisted weight \(-1/3840\), twisted weight \(+1/3840\), and denominator \(\rho(\rho-1)\).

For \(1/2<\beta<1\), define the open-right-strip mass

\[
 B_d(\beta)=
 \sum_{\beta\le\Re\rho<1}|r_d(\rho)|.
\]

The sum is over the actual discrete union of zero occurrences, grouped by the same complex point. It excludes \(\rho=1\) explicitly. No residue of a pole or main term at \(1\) is inserted. Analytic units arising from imprimitive Euler factors do not alter orders in this strip.

The triangle estimate is applied only after preserving that signed grouped formula:

\[
 |r_d(\rho)|\le
 \frac{U(\rho)+V_d(\rho)}
 {3840\,|\rho(1-\rho)|}.
\]

There are exactly \(3840\) original characters in each sum. Consequently a uniform single-character estimate averages to the same numerical bound; it is not multiplied by the number of characters modulo \(Md\).

## 2. Original narrow disks already give the whole \(7/8\) strip

Let \(\theta=7/8\). For each integer \(n\ge5\), use the existing centers

\[
 c_{n,\pm}=2\pm i(n+1/2)
\]

and scale \(1.9=19/10\). The existing inner radius is \(0.65=13/20\) and outer radius \(0.95=19/20\) in the scaled variable. Every point with

\[
 \theta\le\Re\rho<1,\qquad
 n\le|\Im\rho|<n+1
\]

lies in the appropriate inner disk, since

\[
 |\rho-c_{n,\pm}|^2\le
 (9/8)^2+(1/2)^2
 =97/64
 <(247/200)^2.
\]

The difference between the last two squared radii is exactly \(6/625\). Thus the original Jensen count bounds the whole strip window, not only its boundary line. The proof uses the same outer disk and growth constants. In particular its denominator remains \(\log(19/13)\).

For every \(\rho\) and every \(n\le|\Im\rho|\),

\[
 |\rho(1-\rho)|
 =\sqrt{((\Re\rho)^2+(\Im\rho)^2)
 ((1-\Re\rho)^2+(\Im\rho)^2)}
 \ge|\Im\rho|^2\ge n^2.
\]

The previously derived single-character tail therefore also holds for this whole open strip:

\[
 \sum_{\substack{\theta\le\Re\rho<1\\|\Im\rho|\ge N}}
 \frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}
 {|\rho(1-\rho)|}
 \le
 E(q,N):=
 \frac{2[\log(24q(N+5))+1]}
 {(N-1)\log(19/13)},\qquad N\ge5.
\]

Positive and negative ordinate windows are counted separately, including integer endpoints through the half-open partition. No symmetry assumption or extra factor is needed.

### Same prime and the existing \(49/1000\) estimate

Use the already audited Montgomery selector: cofinally many allowed primes \(d\) have every actual twist zero-free in the relevant right rectangle through height \(\sqrt d\). Choose one such prime with \(d\ge\max(10^8,T^2)\), and let \(N=\lfloor\sqrt d\rfloor\). Then \(N\ge10000\), and the original height requirement \(T\) is covered by \(\sqrt d\ge T\). This does not require the generally stronger assertion \(N\ge T\) when \(T\) is not integral.

The published finite verification eliminates the entire untwisted strip through height \(5000\), while this same selected prime eliminates the twisted strip through height \(\sqrt d\). The existing quantitative estimates consequently give

\[
 \boxed{\quad
 B_d(7/8)
 \le E(M,5000)+E(Md,N)
 <\frac3{125}+\frac1{40}
 =\frac{49}{1000}.
 \quad}
\]

In particular, the finite actual signed contribution below height \(5000\) is zero. This whole-strip improvement uses the same original prime selection and no new nonvanishing hypothesis.

## 3. Wider disks, uniformly for every fixed \(\beta>1/2\)

Keep the centers, scale and outer radius unchanged. Replace the inner radius by \(0.85=17/20\). For every point with \(\beta\le\Re\rho<1\), where \(1/2<\beta<1\), in the \(n\)-th ordinate window,

\[
 |\rho-c_{n,\pm}|^2
 \le (3/2)^2+(1/2)^2
 =5/2
 <(323/200)^2.
\]

The last squared-radius difference is \(4329/40000>0\). Hence the same growth estimate and the same discrete tail summation yield, uniformly in this strip location,

\[
 \sum_{\substack{\beta\le\Re\rho<1\\|\Im\rho|\ge N}}
 \frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}
 {|\rho(1-\rho)|}
 \le
 \widetilde E(q,N):=
 \frac{2[\log(24q(N+5))+1]}
 {(N-1)\log(19/17)},\qquad N\ge5.
\]

The lower real part of the outer disk is still \(2-1.9(0.95)=0.195\). Thus the principal-character and nonprincipal growth arguments require no changed constant.

The finite verification applies to every primitive conductor \(f\mid M\), since \(f\le18480<400000\) and the published common height is at least \(10^8/18480>5000\). It rules out all zeros in the entire strip \(\Re\rho>1/2\), \(\Re\rho<1\), up to that height. Its symmetric count includes real ordinates. For the conductor-one principal case, use the already documented rigorous zeta verification and the elementary eta positivity argument on the real interval \((0,1)\).

Since

\[
 \log(19/17)>1/9,\qquad
 \log(24M\cdot5005)<87/4,
\]

one obtains

\[
 \widetilde E(M,5000)
 <\frac{819}{9998}<\frac1{12}.
\]

Both inequalities are strict; the second rational comparison is \(9828<9998\).

## 4. Polynomial heights, dyadic saving, and an explicit tail

Fix \(\beta\in(1/2,1)\), and choose

\[
 0<a<\frac{2\beta-1}{4(1-\beta)}.
\]

The independently audited extension of the Heath-Brown and Corrigan--Zhao proofs to a fixed complex character gives

\[
 \sum_{\substack{\eta\ {\rm primitive\ quadratic}\\q\asymp Q,\ (q,f)=1}}
 N(\beta,H,\xi\eta)
 \ll_{\xi,\beta,\varepsilon}
 (QH)^\varepsilon
 (Q^3H^4)^{(1-\beta)/(2-\beta)}.
\]

This is a derived fixed-twist corollary, not the literal pure-quadratic published theorem. It applies to the actual primitive characters of conductor \(f\mid M\); their twists have conductor \(fd\). The published zero count includes \(\Im\rho=0\). Summing over the fixed finite original family changes only the constant.

On a dyadic prime block \(X\le d<2X\), use \(H=(2X)^a\), so a failure below a prime's own height \(d^a\) is included in the counted rectangle. Put

\[
 e=\frac{(3+4a)(1-\beta)}{2-\beta}<1,\qquad
 \delta=\frac{1-e}{2}>0.
\]

Choosing the density epsilon to be \((1-e)/(2(1+a))\) gives a bound \(C X^{1-\delta}\) for the bad primes in that block. Consequently, with \(r=2^{-\delta}<1\),

\[
 \sum_{\substack{d\ {\rm bad}\\2^k\le d<2^{k+1}}}
 \frac{\log d}{d}
 \le C(\log2)(k+1)r^k,
\]

and the tail of this weighted sum satisfies the explicit bound

\[
 \sum_{\substack{d\ {\rm bad}\\d\ge2^K}}\frac{\log d}{d}
 \le C(\log2)r^K
 \left(\frac{K+1}{1-r}+\frac{r}{(1-r)^2}\right).
\]

The pinned divergence of \(\sum\log d/d\) over allowed primes therefore gives cofinally many good allowed primes. No prime-number asymptotic in progressions is needed.

For one such prime let \(N=\lfloor d^a\rfloor\). If \(d^a\ge5\), then \(N+5\le2d^a\) and \(N-1\ge d^a/2\), so

\[
 \boxed{\quad
 \widetilde E(Md,N)
 \le
 \frac{4[(1+a)\log d+\log(48M)+1]}
 {\log(19/17)\,d^a}
 \longrightarrow0.
 \quad}
\]

The constants \(a,\beta\) are fixed before the prime is selected. By cofinality choose a single good prime large enough that \(N\ge\max(5000,T)\) and this bound is below \(1/60\). Its finite actual signed contribution below height \(5000\) vanishes, and

\[
 \boxed{\quad
 B_d(\beta)
 \le\widetilde E(M,5000)+\widetilde E(Md,N)
 <\frac1{12}+\frac1{60}=\frac1{10}.
 \quad}
\]

This is a same-prime estimate. Increasing the cutoff after fixing a prime is not being used to infer finite-height avoidance for that prime.

## 5. Original \(7/8\) finite-height requirement when \(\beta>7/8\)

For \(\beta\le7/8\), avoidance of the larger \(\beta\)-right rectangle already implies the original \(7/8\) requirement through the requested height.

For \(\beta>7/8\), that implication alone would be false. To retain the original requirement as well, define bad primes to include either failure of the growing \(\beta\)-rectangle or failure of the original fixed \(7/8\)-rectangle through height \(T\). The latter set has a convergent weighted prime sum: the same density estimate at \(\beta=7/8\), with fixed height at least \(\max(2,T)\), gives a dyadic count \(O_{M,T,\varepsilon}(X^{1/3+\varepsilon})\). Choose any \(\varepsilon<2/3\), and apply the preceding dyadic argument. The union of the two bad sets is still summable, leaving cofinally many allowed primes.

An alternative, weaker height choice is to select \(a\) using \(\min(\beta,7/8)\) and avoid that larger rectangle through \(d^a\).

## 6. Scope, circularity and source status

These are unweighted absolute residue-norm estimates. They do not bound the factors \(x^{\Re\rho-\beta}\) attached to poles strictly right of the target boundary. For any fixed nonzero residue there, this factor grows without bound as \(x\) increases. Thus a small strip mass does not establish exact cancellation or absence of those poles.

The density selector may choose different primes when the height or exponent changes. Its constants need not remain uniform as \(\beta\downarrow1/2\). It supplies no prime with all-height avoidance. None of the estimates above assumes nonvanishing in the open right strip, and none establishes the global nonvanishing conclusion required by the existing endpoint receiver.

**SevenEighthsNonvanishing remains explicit wherever that receiver uses it. RH, Step 4, S2.04 and the independent closing inequalities remain OPEN.** The new Lean roots in SignedBoundaryTail.lean still assert boundary-only estimates and have not been compiled. This note does not extend their formal scope or change any verification status.

Primary references used in the audit:

- D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arithmetica 72 (1995), Corollaries 1 and 3 and the upper-bound argument in section 10, equations (26)--(27): https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=1
- C. C. Corrigan and L. Zhao, *Zero density theorems for families of Dirichlet L-functions*, arbitrary-family detector in section 2 and quadratic proof in section 4, equations (4.2)--(4.5): https://web.maths.unsw.edu.au/~ccorrigan/pp002.pdf
- D. J. Platt, *Numerical computations concerning the GRH*, Theorem 3.2 and Theorem 7.1: https://arxiv.org/pdf/1305.3087
- The original Montgomery density input and the principal-zeta verification are recorded with their exact hypotheses in the main signed-boundary research note and the existing tail_math.md audit. This addendum introduces no changed hypothesis for those inputs.
