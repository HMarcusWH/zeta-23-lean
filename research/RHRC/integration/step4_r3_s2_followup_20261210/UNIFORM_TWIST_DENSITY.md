# Fixed complex characters and growing-height quadratic-twist avoidance

**Date:** 2026-12-10. **Status:** DERIVED mathematical corollary from the cited primary proofs; no Lean theorem, admission, or build receipt. This note does not modify the frozen boundary-frequency sources or establish all-height avoidance. The original signed-residue argument can continue to use its separately documented all-character density estimate.

## 1. Result and precise scope

Fix a primitive Dirichlet character \(\xi\) of conductor \(f\), possibly nonreal. Let \(\eta\) range over primitive quadratic characters of conductor \(q\asymp Q\) with \((q,f)=1\). Then \(\xi\eta\) is primitive of conductor \(fq\). The following bound follows by the coefficient substitution and moment argument given below:

\[
\boxed{\quad
\sum_{\substack{\eta\text{ primitive quadratic}\\
 q\asymp Q,\ (q,f)=1}}
 N(\beta,T,\xi\eta)
 \ll_{\xi,\beta,\varepsilon}
 (QT)^\varepsilon
 (Q^3T^4)^{(1-\beta)/(2-\beta)},
 \quad \tfrac12<\beta<1,\quad Q,T\ge2.
\quad}
\tag{D}
\]

Here \(N\) counts zeros in \(\Re s\ge\beta\), \(|\Im s|\le T\), as in Corrigan–Zhao. Real zeros are included. A finite collection of fixed characters may be summed with constants depending on that collection. The statement concerns every fixed \(\beta>1/2\); no uniformity of constants as \(\beta\downarrow1/2\) is asserted.

The displayed statement is a **derived fixed-twist corollary**, not the literal statement of Corrigan–Zhao's Theorem 1.4 or Heath-Brown's Theorem 2. Those named theorems concern real/quadratic characters. The proof below identifies the transformations that justify using their arguments for a fixed complex character.

For primes \(d\asymp X\), put \(T=X^a\). The power of \(X\) in (D), before the arbitrarily small epsilon loss, is

\[
e(\beta,a)=\frac{(3+4a)(1-\beta)}{2-\beta}.
\]

Consequently \(e(\beta,a)<1\) whenever

\[
\boxed{\qquad
0<a<\frac{2\beta-1}{4(1-\beta)}.
\qquad}
\tag{H}
\]

This interval is nonempty for **every** fixed \(\beta>1/2\). Choosing epsilon small enough absorbs its loss into the strict power saving. The number of bad primes is then \(O(X^{1-\delta})\) for some \(\delta>0\). On a dyadic block use \(T=(2X)^a\), so the estimated bad set contains every prime whose twist fails below its own height \(d^a\). Its total contribution to the logarithmically weighted reciprocal sum is bounded by

\[
\sum_{k\ge1} O\!\left((k+1)2^{-k\delta}\right)<\infty.
\]

The original arithmetic input is precisely the divergence of \(\sum_{d\text{ allowed}}\log(d)/d\). It follows that infinitely many allowed primes remain good for the whole fixed finite collection through their height \(d^a\). Given an original finite height \(T_0\), choose one with \(d^a\ge T_0\). The selected prime governs this whole rectangle. No asymptotic count of primes in the allowed class is required.

For a character originally presented modulo \(M=18480\), first pass to its inducing primitive character \(\xi\), of conductor dividing \(M\). For a prime \(d\nmid M\), the twist has primitive conductor \(fd\). The extra Euler factors of an imprimitive presentation have zeros on \(\Re s=0\), so they do not change the region in (D). Summing over the finite original collection is therefore legitimate. The proof does not require the base characters to be real.

## 2. Primary sources

1. D. R. Heath-Brown, **A mean value estimate for real character sums**, *Acta Arithmetica* 72 (1995), 235–275. [Original journal PDF](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=1). Use Corollary 1, printed p. 237; Corollary 3 and the upper bound in Theorem 2, printed p. 238; and the upper-bound proof in section 10, printed pp. 268–269, equations (26)–(27). The later asymptotic evaluation in that section is not needed.

2. C. C. Corrigan and L. Zhao, **Zero density theorems for families of Dirichlet L-functions**, *Bulletin of the Australian Mathematical Society* 108 (2023), 224–235. [Author PDF](https://web.maths.unsw.edu.au/~ccorrigan/pp002.pdf), [published article](https://doi.org/10.1017/S0004972722001617). The arbitrary-family detection argument is in section 2; the relevant quadratic proof is section 4, equations (4.2)–(4.5), followed by its parameter choice. Theorem 1.4 prints the corresponding pure-quadratic bound.

3. C. C. Corrigan, **A note on the zeros of L-functions associated to fixed-order Dirichlet characters**. [Author PDF](https://web.maths.unsw.edu.au/~ccorrigan/nn002.pdf), [published article](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/abs/note-on-the-zeros-of-lfunctions-associated-to-fixedorder-dirichlet-characters/0193F5CC46CC7F06787B0854B7FD88D6). Lemma 3.3 supplies a second, shorter route to the range \(\beta>5/8\). Its equation (4.5) gives a separate bound valid for all primitive characters, discussed in section 5 below.

## 3. The fixed complex coefficient is retained in both sieve bounds

Let \(\mathcal Q(Q)\) be the quadratic family in section 1. Heath-Brown's two relevant estimates allow **arbitrary complex coefficients**. Substitute

\[
b_n=a_n\xi(n).
\]

Since \(|\xi(n)|\le1\), Corollary 1 immediately yields

\[
\sum_{\eta\in\mathcal Q(Q)}
\left|\sum_{n\le N}\mu(n)^2a_n(\xi\eta)(n)\right|^2
\ll_{\varepsilon}(QN)^\varepsilon(Q+N)
\sum_{n\le N}\mu(n)^2|a_n|^2.
\tag{S1}
\]

Corollary 3 similarly yields the unrestricted-polynomial estimate

\[
\sum_{\eta\in\mathcal Q(Q)}
\left|\sum_{n\le N}a_n(\xi\eta)(n)\right|^2
\ll_{\varepsilon}(QN)^\varepsilon N(Q+N)
\max_{n\le N}|a_n|^2.
\tag{S3}
\]

Subfamilies and the restriction \((q,f)=1\) only decrease these nonnegative sums. Replacing \(Q\) by the full conductor scale \(fQ\) changes a constant depending on the fixed \(f\).

In particular, the factor \(\xi(\ell^2)\) is still present whenever an integer contains a square factor. It was included in \(b_n\) before the estimate was applied. No step replaces it by one. An unrestricted quadratic large sieve with the squarefree right-hand side would be false; (S3), with its stated supremum bound, is the estimate used for unrestricted coefficients.

## 4. Fourth moment and zero detection

For clarity, close the family under conjugation by including both \(\xi\eta\) and \(\bar\xi\eta\), counting duplicates at most twice. Let

\[
S_\sigma(Q,t)=\sum_{\psi\in\mathcal F_\xi(Q)}|L(\sigma+it,\psi)|^4,
\qquad R=Q(1+|t|).
\]

Every member is a nonprincipal primitive character once \(Q\) is large. Its conductor is comparable to \(fQ\). We now verify the upper-moment argument, including its functional-equation step, for this family.

For \(0<\alpha<\sigma<1\), Mellin inversion and a contour shift give

\[
L(s,\psi)^2
=\sum_{n\ge1}\tau(n)\psi(n)n^{-s}e^{-n/U}
-\frac1{2\pi i}\int_{(\alpha)}
 L(w,\psi)^2\Gamma(w-s)U^{w-s}\,dw.
\tag{M1}
\]

This identity is valid for complex characters. On a dyadic block \(n\asymp N\), (S3), the divisor bound, and \(\Re s=\sigma\) give

\[
\sum_\psi\left|\sum_{n\asymp N}
\tau(n)\psi(n)n^{-s}e^{-n/U}\right|^2
\ll_{f,\varepsilon}(QN)^\varepsilon
 (Q+N)N^{1-2\sigma}e^{-2N/U}.
\]

Dyadic summation and Cauchy–Schwarz therefore bound the polynomial term by

\[
\ll_{f,\sigma,\varepsilon}(RU)^\varepsilon
\{Q+U^{2-2\sigma}\},\qquad \sigma\ge\tfrac12.
\tag{M2}
\]

The primitive functional equation sends \((\psi,\alpha+iv)\) to \((\bar\psi,1-\alpha-iv)\); its root number has absolute value one. Conjugate closure, and the identity \(L(\bar s,\bar\psi)=\overline{L(s,\psi)}\), make the reflected sum the same family. Its conductor factor is bounded by

\[
(fQ(1+|v|))^{2-4\alpha}.
\]

Together with the decay of \(\Gamma(w-s)\), this reproduces the following recurrence. If \(\nu(\sigma)\) denotes the infimum of **nonnegative** admissible exponents in

\[
S_\sigma(Q,t)\ll
\{Q+R^{2-2\sigma}\}R^{\nu(\sigma)+\varepsilon},
\]

then (M1)–(M2) imply

\[
S_\sigma(Q,t)\ll_{f,\sigma,\alpha,\varepsilon}(RU)^\varepsilon
\left\{Q+U^{2-2\sigma}
+U^{2(\alpha-\sigma)}R^{2-4\alpha}
  (Q+R^{2\alpha})R^{\nu(1-\alpha)+\varepsilon}\right\}.
\tag{M3}
\]

Ordinary convexity makes the set of admissible exponents nonempty, and its nonnegative restriction bounds the infimum below by zero. No lower moment estimate is required. For \(\sigma>1/2\), choose \(\alpha=1-\sigma\) and \(U=R^{1+\delta}\). Since epsilon is arbitrary, (M3) gives

\[
\nu(\sigma)\le
\max\{\delta,\nu(\sigma)-(4\sigma-2)\delta\}.
\]

For every positive \(\delta\), this forces \(\nu(\sigma)\le\delta\), hence \(\nu(\sigma)\le0\). At \(\sigma=1/2\), use \(\alpha=1/2-\varepsilon_0\), the bound just proved at \(1-\alpha>1/2\), and \(U=R\). Taking \(\varepsilon_0\) sufficiently small yields

\[
\boxed{\quad
S_{1/2}(Q,t)\ll_{f,\varepsilon}R^{1+\varepsilon}.
\quad}
\tag{M4}
\]

All operations above are upper bounds. The arithmetic input was (S3); the later real-character diagonal asymptotic in Heath-Brown's paper has not been used. Thus (M4) does not assume reality of \(\xi\), any nonvanishing conclusion, or a zero-free region.

We can now apply the arbitrary-family zero-detection argument of Corrigan–Zhao. Its first part uses (S3); its mollifier has coefficients \(\mu(n)\), so its second part uses (S1). Translating an ordinate interval introduces unit phases in the polynomial coefficients, which (S1) and (S3) allow. Thus a centered interval, including ordinate zero, is covered; no real zero is discarded. Integrating (M4) over \([-T,T]\) gives the needed fourth moment \(\ll Q T^2(QT)^\varepsilon\). With auxiliary parameters \(X_0,Y\), the argument in their section 4 therefore gives

\[
\sum_\psi N(\beta,T,\psi)
\ll_{f,\beta,\varepsilon}(QT)^\varepsilon
\left\{
(QT^2)^{1/3}(QT+X_0)^{2/3}
Y^{\frac23(1-2\beta)}
+QT X_0^{1-2\beta}+Y^{2-2\beta}
\right\}.
\tag{Z}
\]

Choose

\[
X_0=QT,\qquad
Y=(Q^3T^4)^{1/[2(2-\beta)]}.
\]

For \(\beta\ge1/2\), these parameters satisfy \(Y\ge X_0\), and their powers remain bounded as \(\beta\) ranges in \([1/2,1)\). The first and third terms of (Z) balance; the second is smaller. Dropping the conjugate half of the family proves (D). This supplies the explicit transformations behind the fixed complex twist corollary.

## 5. Shorter routes and their limits

There are useful independently checkable intermediate routes:

* **Transferred squarefree sieve plus Weyl bound.** Corrigan's arbitrary-family Lemma 3.3, (S1) and its hybrid form \(\Delta(Q,T,N)\ll QT+N\), and the Weyl bound for every primitive character give
  \[
  \sum_\eta N(\beta,T,\xi\eta)
  \ll_{f,\varepsilon}(QT)^{\frac83(1-\beta)+\varepsilon}.
  \]
  This yields polynomial-height avoidance for \(\beta>5/8\), with
  \(0<a<(8\beta-5)/(8(1-\beta))\). It already improves the generic range, but does not approach every exponent above one half.

* **Universal Weyl-based density.** Corrigan's equation (4.5), not only the fixed-order specializations, yields the term
  \[
  (QT)^\varepsilon(Q^8T^5)^{(1-\beta)/(6\beta-3)}
  \]
  for all primitive characters. Comparing this larger family with the allowed primes gives \(\beta>11/14\) and
  \(0<a<(14\beta-11)/(5(1-\beta))\). The order-dividing-60 observation for characters modulo 18480 is valid but unnecessary for this term. At \(\beta=7/8\), this route permits \(a<2\); the near-half usefulness comes from (D), not from this universal term.

These are mathematical derivations from primary literature, separate from the formal project and its admission policy. No advertised bound in this note has been introduced as a Lean axiom.

## 6. What remains unresolved

The result supplies one allowed prime for each growing finite height. As the chosen height increases, the selected prime can change. A density bound containing a positive power of \(T\) does not show that one prime works at every height.

Nor does a small absolute coefficient tail alone remove zeros strictly to the right of a target boundary: for a fixed prime, a nonzero coefficient at \(\Re\rho>\beta\) contributes a factor growing like \(x^{\Re\rho-\beta}\). For uniform estimates over arbitrarily large \(x\), those coefficients must vanish or satisfy an exact cancellation theorem. Assuming that all such residues are absent would insert the missing nonvanishing/cancellation conclusion into the argument.

Accordingly, **SevenEighthsNonvanishing remains an explicit premise wherever the actual endpoint/Cesaro receiver uses it**. This literature-based growing-height selector does not establish that premise, a corresponding nonvanishing premise at \(\beta\downarrow1/2\), all-height fixed-prime avoidance, RH, S2.04, or the independent supplier. Its contribution is a justified mechanism for simultaneous finite avoidance at polynomial heights for the actual fixed complex-character twist family, at every fixed exponent above one half.

## 7. Uniform actual signed boundary mass below one tenth

**Status: DERIVED ON PAPER; no Lean qualification.** Combining (D) with a slightly wider Jensen window strengthens the preceding selector to a bound on the actual grouped residue mass for every fixed boundary \(1/2<\beta<1\). This section uses the finite verification and elementary analytic bounds recorded in the accompanying `SIGNED_BOUNDARY_RESEARCH.md`; the radius change and the resulting constants are given explicitly here.

### Actual coefficient and quantifiers

Keep \(M=18480\) and \(\varphi(M)=3840\). Let \(U(\rho)\) and \(V_d(\rho)\) be the actual sums of natural analytic orders over the untwisted characters modulo \(M\) and their quadratic twists by \(d\). At \(\rho=\beta+i\tau\), retain the coefficient

\[
r_{d,\beta}(\tau)
=\frac{U(\beta+i\tau)-V_d(\beta+i\tau)}
 {3840\bigl[\beta(1-\beta)+\tau^2+i(1-2\beta)\tau\bigr]}.
\tag{R}
\]

This is the original signed occurrence sum: untwisted occurrences have weight \(-1/3840\), twisted occurrences \(+1/3840\), and occurrence denominator \(\rho(\rho-1)\). Grouping gives (R), with denominator \(\rho(1-\rho)\). The norm is taken **after** the signed numerator is grouped. Conjugation of the character family gives
\(r_{d,\beta}(-\tau)=\overline{r_{d,\beta}(\tau)}\).

Define the full actual boundary mass by

\[
A_{d,\beta}=\sum_{\tau\in\mathbb R}|r_{d,\beta}(\tau)|.
\]

The claimed quantifiers are: for every fixed \(\beta\in(1/2,1)\), every finite \(T\ge0\), and every lower size bound \(B\), there is an allowed prime \(d>B\) such that

\[
\operatorname{TwistsAvoid}(d,\beta,T),\qquad
\boxed{A_{d,\beta}<\frac1{10}}.
\tag{B}
\]

For the requested near-half range \(\beta\le7/8\), this avoidance also implies the original finite-height requirement at \(7/8\). For \(\beta>7/8\), that implication is unavailable. To require the original rectangle as well, apply the selector at \(\beta_0=\min\{\beta,7/8\}\), choosing \(a\) below the bound (H) for \(\beta_0\). Its prime simultaneously avoids the \(\beta\) and \(7/8\) rectangles; the mass bound below is unchanged.

Alternatively, retain any exponent \(a\) allowed by (H) for the original
\(\beta>7/8\), and add failure of the fixed-height \(7/8,T\) rectangle to
the bad-prime set. By (D) at \(7/8\), that extra set also has a summable
\(\sum\log d/d\). Its union with the growing-height bad set still leaves
cofinally many allowed primes. This keeps the full exponent range in (H)
when both finite rectangles are requested.

### A uniform explicit tail

For \(n\ge5\), use centers \(2\pm i(n+1/2)\), scale \(19/10\), inner radius \(17/20\), and outer radius \(19/20\). A point on any of the boundaries under consideration with \(n\le|\tau|<n+1\) lies inside the corresponding inner disc, because

\[
(2-\beta)^2+\frac14\le\frac52
<\left(\frac{323}{200}\right)^2,
\qquad
\left(\frac{323}{200}\right)^2-\frac52
=\frac{4329}{40000}>0.
\]

The outer physical radius remains \(361/200\). Its real part is at least \(39/200>0.15\), and its imaginary part satisfies \(|\Im s|+3<n+6\). The existing normalized analytic bound is therefore still \(24q(n+6)\) for a character of level \(q\). The high discs also remain away from the zeta pole. Jensen now uses the radius ratio \(19/17\), so the total multiplicity in the positive and negative windows is at most

\[
\frac{2\log(24q(n+6))}{\log(19/17)}.
\]

For \(\rho=\beta+i\tau\),
\(|\rho(1-\rho)|=|\rho|\,|1-\rho|\ge\tau^2\).
The same discrete logarithmic telescoping inequality as in `SIGNED_BOUNDARY_RESEARCH.md` therefore proves, for every integer \(N\ge5\),

\[
\sum_{\substack{\Re\rho=\beta\\|\Im\rho|\ge N}}
\frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}
 {|\rho(1-\rho)|}
\le
\boxed{\widetilde E(q,N)
:=\frac{2\{\log(24q(N+5))+1\}}
 {(N-1)\log(19/17)}}.
\tag{E}
\]

This bound is uniform in the boundary \(\beta\in(1/2,1)\). Primitive reduction is valid throughout this open strip; its conductor is at most the level \(q\). Averaging over the \(3840\) characters cancels the exact normalization in (R).

### Certified finite part and one selected prime

[Platt's finite GRH verification](https://arxiv.org/pdf/1305.3087), Theorem 7.1, covers primitive conductors \(q\le400000\) to a height at least \(10^8/q\). Its symmetric count includes real zeros. Thus the nonprincipal primitive ancestors of the characters modulo \(18480\) have no zeros with \(\Re\rho>1/2\), \(|\Im\rho|<5000\). The conductor-one case follows from the [Platt–Trudgian zeta verification](https://arxiv.org/abs/2004.09765), conjugation for negative heights, and the elementary eta-series argument on the real interval \((0,1)\). These are external published computation theorems; their certificates were not replayed or formalized in this lane.

Consequently \(U(\beta+i\tau)=0\) whenever \(|\tau|<5000\). From (E), the averaged full untwisted boundary mass satisfies

\[
A_{U,\beta}\le\widetilde E(M,5000)
<\frac{819}{9998}<\frac1{12}.
\tag{U}
\]

The rational comparison uses
\(\log(19/17)>1/9\) and
\(\log(24M\cdot5005)<87/4\), the latter logarithm having argument \(2219817600\). Hence the intermediate bound is exactly
\(2(91/4)\cdot9/4999=819/9998\).
The first logarithm inequality follows from the first positive term of
\(2\operatorname{atanh}(1/18)\); the second is certified by the positive exponential partial sum already recorded for the fixed-height tail.

Choose a positive \(a\) as in (H), using \(\beta_0\) instead if the original \(7/8\) rectangle is also required. Among the cofinal good allowed primes, choose one \(d>B\) sufficiently large that

\[
d^a\ge T,\qquad
N=\lfloor d^a\rfloor\ge5000,\qquad
\widetilde E(Md,N)<\frac1{60}.
\tag{P}
\]

The final inequality can be met by the explicit estimate, valid for \(d^a\ge5\),

\[
\widetilde E(Md,\lfloor d^a\rfloor)
\le\frac{4\{(1+a)\log d+\log(48M)+1\}}
 {\log(19/17)\,d^a}\longrightarrow0.
\tag{P1}
\]

Indeed \(N-1\ge d^a/2\) and \(N+5\le2d^a\) in that range.
For this very same prime, avoidance through \(d^a\) makes \(V_d(\rho)=0\) whenever \(\Re\rho\ge\beta\) and \(|\Im\rho|\le d^a\). Its entire twisted boundary mass is therefore bounded by \(\widetilde E(Md,N)\).

At the literal cutoff \(5000\), the signed finite part is exactly zero:

\[
\sum_{|\tau|<5000}|r_{d,\beta}(\tau)|=0.
\]

The complementary infinite tail includes equality at the cutoff and obeys

\[
\begin{aligned}
A_{d,\beta}
&=\sum_{|\tau|\ge5000}|r_{d,\beta}(\tau)|\\
&\le\widetilde E(M,5000)+\widetilde E(Md,N)\\
&<\frac1{12}+\frac1{60}=\frac1{10}.
\end{aligned}
\tag{S}
\]

The intermediate twisted interval \(5000\le|\tau|<N\) contributes zero by the same prime's avoidance. These different family cutoffs do not select different primes. The inequality \(|U-V_d|\le U+V_d\) bounds the actual signed coefficient and retains every possible cancellation in its definition.

### A stronger unweighted observation and the remaining obstruction

The enlarged inner discs in fact contain all points with \(\beta\le\Re\rho<1\) in each height band. Thus, writing
\(r_d(\rho)=(U(\rho)-V_d(\rho))/(3840\rho(1-\rho))\)
for the actual grouped residue at any such point, the same selected prime satisfies the stronger corollary

\[
\boxed{\quad
\sum_{\beta\le\Re\rho<1}|r_d(\rho)|
\le\widetilde E(M,5000)+\widetilde E(Md,N)
<\frac1{10}.
\quad}
\tag{RS}
\]

The point \(\rho=1\) is explicitly excluded by this strip. Its finite contribution is exactly
\[
\sum_{\substack{\beta\le\Re\rho<1\\|\Im\rho|<5000}}
|r_d(\rho)|=0.
\]
To prove (RS), sum the actual orders over the whole strip inside each Jensen disc, use \(|\rho(1-\rho)|\ge|\Im\rho|^2\), and apply the same telescoping bound. The finite verification and selected avoidance cover the corresponding whole strip below their cutoffs. The interval between the two cutoffs is again paid by the same prime's exact twist avoidance. This remains an **unweighted** coefficient norm bound.

Neither the line bound nor this stronger unweighted strip bound controls the full normalized prime-error expression at exponent \(\beta\). A remaining coefficient at \(\Re\rho>\beta\) is multiplied by \(x^{\Re\rho-\beta}\). Its small unweighted norm does not prevent growth for arbitrarily large \(x\). No all-height avoidance, exact right-side cancellation, or \(\beta\)-nonvanishing premise has been deduced. **SevenEighthsNonvanishing remains explicit in the existing endpoint receiver; (B) is a paper arithmetic mass result, not S2.04 or a full error estimate.**
