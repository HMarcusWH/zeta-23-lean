# GWIN · Fixed-modulus arithmetic and a shorter balanced-window test

12 December 2026 · Mathematical note for [PR #333 at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101)

**Result.** For every fixed positive modulus, the exact progression estimate in §1 holds eventually with \(C=1\) and \(c=1/20\). The threshold can depend on the modulus. The corresponding two arithmetic errors admit the required absolute selector at \(T^2\), simultaneously for all allowed coefficients. In fact the estimate holds throughout a final portion of the interval. This yields an equivalent shorter test for the balanced-window target, with no coefficient search in the test itself.

**Evidence.** These are paper deductions from published theorems. The direct application of Koukoulopoulos was already recorded in the [R3 audit](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/integration/step4_r3_handbacks_20261210/R3_GWIN/evidence/literature/APVK_literature_and_formal_gap_audit.md). The numerical witnesses below come from a separate contour argument. The centering argument uses the exact character expansion and avoids a diagonal signed-window hypothesis. The final reduction preserves one prime, one amplitude and one choice of coefficient at each first-scale point. No new Lean compilation or admission is claimed.

## 1. Literal progression target

Write
\[
 f(v)=\frac{v^{3/5}}{(\log v)^{1/5}},\qquad V_c(x)=e^{-c f(\log x)}.
\]
Only large positive real arguments occur. For \(q\ge1\) and \(a\in(\mathbb Z/q\mathbb Z)^\times\), put
\[
 \psi_{q,a}(x)=\sum_{1\le n\le\lfloor x\rfloor}[n\bmod q=a]\Lambda(n),
 \qquad
 \vartheta_{q,a}(x)=\sum_{\substack{p\le x\\p\bmod q=a}}\log p.
\]

**Theorem 1.** There is an \(X_q\) such that, for every reduced \(a\) and every real \(x\ge X_q\),
\[
 \max\!\left(\left|\psi_{q,a}(x)-x/\varphi(q)\right|,
             \left|\vartheta_{q,a}(x)-x/\varphi(q)\right|\right)
 \le x V_{1/20}(x). \tag{1}
\]
The first component supplies [FixedModulusAPVK](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Analytic/GWIN/FixedConductorClasses.lean#L134-L141) verbatim. Each unit has a representative coprime to \(q\). The indicator is equality in the residue ring. A positive integer satisfies \(n\le x\) precisely when \(1\le n\le\lfloor x\rfloor\). There is no half-weight at an integer endpoint. The constants precede the residue class and even the threshold is common to the finitely many classes. The zero modulus is excluded.

**Short proof of the required existential statement.** Koukoulopoulos [K, Thm. 1.1] gives the first inequality with some positive constants and the displayed VK shape, for \(q\le(\log x)^A\). Choose \(A=1\), then take \(x\) beyond the theorem's threshold and \(\max(e^q,e^e)\). This yields the original existential predicate at every fixed positive modulus. Higher prime powers contribute at most \(2\sqrt{x}\log x\) by [the residue-class comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Analytic/GWIN/ResidueClassPrimePower.lean#L40-L90). This is \(o(xV_c(x))\) for any fixed \(c>0\). Enlarging the constant gives the prime-only estimate too. The quoted theorem supplies no numerical value for its exponential constant.

## 2. Numerical witnesses from a zero-free region

We prove (1) with the stated witnesses. Fix \(q\ge3\). All implicit constants below may depend on this fixed modulus and are uniform over its characters and reduced classes. Let
\[
 L=\log x,\quad F=f(L),\quad H=e^{F/8},\quad
 \eta=\frac{F}{16L},\quad b=1+\frac1L,\quad h=x e^{-F/20}.
\]
Thus \(\eta\to0\), \(F/\log L\to\infty\), and \(h/x\to0\).

### 2.1. A strip including small heights

For each Dirichlet character \(\chi\bmod q\) let
\(G_\chi(s)=(s-1)^{\delta_\chi}L(s,\chi)\), with \(\delta_\chi=1\) for the principal character and zero otherwise. Use the analytic extension at 1. Khale [H, Thm. 1.1, (1.2)] gives nonvanishing for \(|t|\ge10\) and
\[
 \sigma\ge1-1/D_q(|t|),\qquad
 D_q(y)=10.5\log q+61.5(\log y)^{2/3}(\log\log y)^{1/3}.
\]
The denominator is increasing for \(y\ge10\). Direct substitution gives
\[
 \frac{D_q(H+1)F}{L}\longrightarrow
 61.5\left(\frac{3}{320}\right)^{1/3}<14.
\]
Indeed \(\log(H+1)\sim F/8\), \(\log\log(H+1)\sim(3/5)\log L\), and \(F^{5/3}=L/(\log L)^{1/3}\). Since \(9\eta/8=9F/(128L)<F/(14L)\), for all sufficiently large \(x\) every \(G_\chi\) is nonzero on
\[
 1-9\eta/8\le\sigma\le2,\qquad 10\le|t|\le H+1. \tag{2}
\]

Here is the small-height justification, including potential real exceptional zeros. The nonprincipal character prefix sums are bounded by \(q\) by periodicity. Partial summation gives holomorphy on \(\sigma>0\) and \(L(s,\chi)=s\int_1^\infty (\sum_{n\le y}\chi(n))y^{-s-1}\,dy\) there. For the principal character use \(\zeta(s)\prod_{p\mid q}(1-p^{-s})\) and
\(\zeta(s)=s/(s-1)-s\int_1^\infty \{y\}y^{-s-1}\,dy\).
The regularized principal value at 1 is positive. Euler products give nonvanishing to the right of 1. For \(\sigma>1\), their logarithms and \(3+4\cos v+\cos(2v)=2(1+\cos v)^2\) give
\[
 \zeta(\sigma)^3 |L(\sigma+it,\chi)|^4
 |L(\sigma+2it,\chi^2)|\ge1.
\]
A zero at \(1+it\) forces the left side to tend to zero unless \(t=0\) and \(\chi^2\) is principal. For a real nonprincipal character, a zero at 1 would make \(\zeta(s)L(s,\chi)\) holomorphic on \(\sigma>0\). Its Dirichlet coefficients \(a_n=\sum_{m\mid n}\chi(m)\) are nonnegative by the local geometric sums, with \(a_{k^2}\ge1\). Taylor expansion at 2 evaluated at \(1/2\) would give a finite sum \(\sum_n a_n n^{-1/2}\). In detail the Taylor radius is at least 2, termwise differentiation at 2 is absolutely convergent at each order, and Tonelli sums the nonnegative terms \(a_n n^{-2}((3/2)\log n)^j/j!\). The squares alone diverge. This proves nonvanishing on the line. Compactness for \(|t|\le10\) and finiteness of the character set now give a positive common strip width at low height. Eventually \(9\eta/8\) is smaller. This argument makes no uniform claim as \(q\) varies.

### 2.2. Logarithmic derivatives on the integration contour

On the entire strip (2), extended to \(|t|\le H+1\), the integral formulas just given imply \(|G_\chi(s)|\ll_q(H+3)^2\). At each height \(|t|\le H\), center a disk at \(z=1+\eta/8+it\) of radius \(5\eta/4\). It lies in this strip for large \(x\). The reciprocal Euler product gives
\[
 |L(z,\chi)|\ge\zeta(1+\eta/8)^{-1}
 \ge \eta/(8+\eta),
 \qquad |G_\chi(z)|\gg\eta^2.
\]
Choose the holomorphic logarithm \(g(w)=\log(G_\chi(w)/G_\chi(z))\) with \(g(z)=0\). The real part is at most \(M\ll_q\log(H+3)+\log(1/\eta)\), taking a positive upper bound. The map \(g/(2M-g)\) has modulus at most 1. Schwarz's lemma bounds it by \(19/20\) within radius \(19\eta/16\). Hence \(|g|\le38M\) there, and Cauchy's estimate gives \(|g'|\le608M/\eta\) within radius \(9\eta/8\). This last disk covers the segment \([1-\eta,b]+it\) for large \(x\). Thus the regularized logarithmic derivative is \(O_q(L)\) there because \(M=O_q(F)\).

Let
\[
 D_a(s)=\sum_{n\ge1}\frac{[n\bmod q=a]\Lambda(n)}{n^s}
 =\frac1{\varphi(q)}\sum_{\chi\bmod q}\overline{\chi(a)}
       \left(-\frac{L'}{L}(s,\chi)\right)
 \quad(\Re s>1).
\]
The equality follows by orthogonality and the absolutely convergent Euler-product derivatives. The second expression continues to the rectangle with real sides \(1-\eta,b\) and heights \(\pm H\). Its sole pole is at 1 with residue \(1/\varphi(q)\). Restoring the principal term \(1/(s-1)\) costs at most \(1/\eta\) on the left and \(1/H\) on the horizontal sides, so \(|D_a|\ll_q L\) on all three sides. On the full right line, \(|D_a|\le\sum_{n\ge1}(\log n)n^{-b}\ll L^2\) by integral comparison.

### 2.3. Unsmoothing without a lost factor on the left edge

Write \(J(y)=\sum_{n\ge1}[n\bmod q=a]\Lambda(n)(y-n)_+\). For \(y>0\),
\[
 J(y)=\frac1{2\pi i}\int_{b-i\infty}^{b+i\infty}
       D_a(s)\frac{y^{s+1}}{s(s+1)}\,ds .
\]
For completeness, the inverse integral of \(z^s/(s(s+1))\) equals \(1-z^{-1}\) for \(z>1\) and zero for \(0<z\le1\). Close to the left for \(z>1\) and collect the poles at 0 and \(-1\), or to the right for \(z\le1\). Rectangles of height \(R\) and far side \(\pm R\) have vanishing extra integrals by the quadratic denominator and bounded numerator along the chosen direction. Set \(z=y/n\), multiply by \(y\), and interchange the absolutely convergent sum and integral.

For \(\epsilon=1,-1\), define \(Q_\epsilon=(J(x+\epsilon h)-J(x))/(\epsilon h)\). Positivity gives
\(Q_{-1}\le\psi_{q,a}(x)\le Q_1\) even at integer \(x\). The corresponding kernel is
\[
 K_\epsilon(s)=
 \frac{(x+\epsilon h)^{s+1}-x^{s+1}}{\epsilon h\,s(s+1)}
 =\frac1{\epsilon h\,s}\int_x^{x+\epsilon h}y^s\,dy .
\]
On \(1-\eta\le\sigma\le b\) we have
\[
 |K_\epsilon(s)|\ll x^\sigma/|s|,
 \qquad
 |K_\epsilon(s)|\ll x^{\sigma+1}/(h|s(s+1)|).
\]
The first estimate avoids an \(x/h\) penalty on the shifted line. The second makes the original tails absolutely summable.

Truncate at \(\pm H\) and shift left. The residue contributes \((x+\epsilon h/2)/\varphi(q)\). The original tails, the horizontal sides and the shifted vertical side contribute in absolute value at most, respectively,
\[
 O\!\left(\frac{x^2 L^2}{h H}\right),\qquad
 O_q\!\left(\frac{x L}{H}\right),\qquad
 O_q\!\left(x^{1-\eta} L\log(2H)\right).
\]
Here \(x^b=ex\), the horizontal length is bounded, and the left vertical integral uses \(\int_{-H}^H |1-\eta+it|^{-1}dt\ll\log(2H)\). After division by \(x\), these three bounds are polynomial factors in \(L\) times \(e^{-3F/40}, e^{-F/8}, e^{-F/16}\), respectively. Each is \(o(e^{-F/20})\). Consequently
\[
 \left|\psi_{q,a}(x)-x/\varphi(q)\right|
 \le \frac{h}{2\varphi(q)}+o_q(h). \tag{3}
\]
This proves (1) for \(q\ge3\) since the higher-power correction is \(o(h)\). For \(q=1\) sum the two reduced classes modulo 3 and restore the powers of 3, costing at most \(\log x\). Formula (3) gives \(h/2+o(h)\) in total. For \(q=2\) remove powers of 2 at the same logarithmic cost. This proves (1) in the full positive domain. The constants in the eventual comparison are numerical. No practical value of \(X_q\) has been computed.

## 3. Carrying the estimate to the actual signed error

Fix [a parameter \(P\)](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/Different.lean#L29-L83). Use \(d=P.d\) and separately \(M=P.N_0\) and \(M=1\). The prime \(d\equiv7\bmod 8\), \(M>0\), and \((M,d)=1\). Indeed \(N_0\) divides \(2(d+1)\), is a multiple of \(18480\), and does not divide \(d+1\). This forces \(8\mid d+1\), and no odd prime divisor of \(d\) can divide \(N_0\). The two progression moduli are exactly \(P.N_0 P.d\) and \(P.d\). These are fixed before all later cutoffs and coefficients. The argument works more generally for any fixed \(M,d\) with the three stated properties.

Use [the source definitions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean#L30-L48)
\[
 \lambda(n)=[n\equiv1\bmod M]\Lambda(n)(1-\chi_d(n)),\qquad
 A_M(y)=\sum_{n\le y}\lambda(n),\qquad
 \mu_M=1/\varphi(M),\qquad E_M(y)=A_M(y)-\mu_M y,
\]
where \(\chi_d\) is the Legendre character with value zero on multiples of \(d\). For each \(r\ne0\bmod d\), the Chinese remainder theorem gives a reduced class modulo \(Md\) above \((1,r)\). These classes carry nonnegative weights of total \(d-1\), since \(\sum_{r\ne0}\chi_d(r)=0\). Their main term is \((d-1)y/\varphi(Md)=\mu_M y\). In the remaining class \(r=0\) only powers of \(d\) contribute, with total at most \(\log y\). Thus (1) gives eventually
\[
 |E_M(y)|\le(d-1)y V_{1/20}(y)+\log y
 \le d\,y V_{1/20}(y)
 \le \frac{y}{(\log y)^2}e^{-f(\log y)/25}. \tag{4}
\]
The last step uses \(\log d+2\log v\le f(v)/100\) eventually at \(v=\log y\). Since \(f(v)/(25v^{11/20})\to\infty\), (4) supplies [FixedConductorChebyshev](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Analytic/GWIN/FixedConductorTransfer.lean#L21-L35) with coefficient 1. Retaining \(f(v)/25\) gives the shorter window in §4.

### The centering constant and its sign

Let \(\widetilde L(s,\xi)\) be the regularized function \(G_\xi(s)\) at the character's own modulus, as in [entireL and quadTwist](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/General/NumberTheory/QuadField.lean#L26-L39). Write
\[
 B_M(s)=\frac{\displaystyle
 \sum_{\xi\bmod M}
 \left(\frac{\widetilde L'}{\widetilde L}(s,\xi\chi_d)
             -\frac{\widetilde L'}{\widetilde L}(s,\xi)\right)-1}{\varphi(M)}.
\]
This is exactly \(\mathrm{logDerivMean}(d,M,s)\). The \(-1\) occurs once after summing. The twists are at modulus \(Md\) and include the actual Euler factors. None is principal, by choosing a nonsquare modulo \(d\) over \(1\bmod M\). For \(z>0\) real, character orthogonality and the principal pole give
\[
 \sum_{n\ge1}\frac{\lambda(n)}{n^{1+z}}
 =\frac{\mu_M}{z}+B_M(1+z)+\mu_M .
\]
This is [lambdaClass_series_pole_and_regular](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorDirichletSeries.lean#L47-L72). On the other hand, integrating the nonnegative coefficients gives
\[
 (1+z)\int_1^\infty \frac{A_M(t)}{t^{2+z}}\,dt
 =\frac{\mu_M}{z}+\mu_M
   +(1+z)\int_1^\infty\frac{E_M(t)}{t^{2+z}}\,dt.
\]
Subtract the pole and the common \(\mu_M\). By (4), \(2|E_M(t)|/t^2\) is integrable and dominates the last integrand including \(1+z\) for \(0<z\le1\). The regularized functions are nonzero at 1. Passing to the limit proves
\[
 \Re B_M(1)=\int_1^\infty E_M(t)t^{-2}\,dt .
\]
The [exact finite Abel identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/BoundaryPrimePopulation.lean#L20-L39) now yields, for \(x\ge1\),
\[
 R_M(x):=\mathrm{primeError}(d,M,x)
 =\sum_{n\le x}\lambda(n)(1/n-1/x)-\mu_M\log x-\Re B_M(1)
 =-\int_x^\infty E_M(t)t^{-2}\,dt. \tag{5}
\]
The endpoint term at \(n=x\) vanishes. This calculation independently settles the offset and the minus sign. No polar-window argument enters it.

For large \(v\), \(f\) is increasing since \(v f'(v)/f(v)=3/5-1/(5\log v)\). Therefore
\[
 |R_M(e^v)|\le\int_v^\infty e^{-f(w)/25}w^{-2}\,dw
 \le v^{-1}e^{-f(v)/25}\le e^{-v^{11/20}}. \tag{6}
\]
This gives [StretchedExponentialTail](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Analytic/GWIN/FixedPrimeTail.lean#L16-L18) with witness 1 at each of the two moduli. The single maximum of the two fixed thresholds works for the pair.

## 4. A common absolute bound on the late part of the window

**Theorem 2.** Set
\[
 U(T)=2048\, T^{5/3}(\log T)^{1/3}.
\]
For every fixed admissible pair \(M,d\), eventually in real \(T\),
\[
 T\le U(T)\le T^2,\qquad
 \forall u\ge U(T),\ \forall A\in[0,e^T],\qquad
 |R_M(e^u)-A R_1(e^u)|\le e^{-T}. \tag{7}
\]
Indeed \(U(T)/T\to\infty\) and \(U(T)/T^2\to0\). Once \(U(T)\le T^2\), we have
\[
 f(U(T))^5=\frac{2048^3 T^5\log T}{\log U(T)}
 \ge\frac{2048^3}{2}T^5>75^5 T^5 .
\]
By (6) both errors are bounded in absolute value by \(e^{-3T}\) for all these \(u\). The triangle inequality and \((1+e^T)e^{-3T}\le e^{-T}\) for \(T\ge1\) prove (7).

In particular \(u=T^2\) lies in the prescribed closed interval independently of \(A\). Taking \(M=P.N_0\) proves the conclusion of [quadratic_primeError_selector_of_ap_vk](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedConductorQuadraticSelector.lean#L99-L112) on paper, including the absolute value. The stronger lower endpoint \(U(T)=o(T^2)\) follows from the numerical version of the progression estimate. If only [K] is used, replacing 2048 by a sufficiently large constant depending on its exponent gives the same order of growth.

## 5. An equivalent balanced-window test without coefficient search

This section concerns the [balancedGood target](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S34Slack/Targets.lean#L8-L21) and its [pointwise predicate](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Common/Definitions.lean#L31-L36). Use \(M=18480\), an allowed prime \(d\), fixed \(s>0\), \(C>0\) and \(x\ge2\). Put
\[
 T=10^6\log x,\quad I=[T,U(T)],\quad
 w=x^{-1/2+s},\quad g=R_M(x)-Cw,\quad
 r(u)=R_M(e^u),\quad b(u)=R_1(e^u).
\]
Use the following two tests on \(I\).

1. For every \(u\in I\), \(g\le r(u)-e^T\min(b(u),0)\).
2. For every \(u,v\in I\) with \(b(u)<0<b(v)\),
\[
 (b(v)-b(u))g\le b(v)r(u)-b(u)r(v). \tag{8}
\]

**Theorem 3.** For each \(s>0\), the set of primes satisfying the original \(\mathrm{balancedGood}(s,d)\) is exactly the set satisfying its original fixed-amplitude, cofinal, complete first-window quantifiers with tests 1–2 replacing the pointwise residual. One may require \(T\le U(T)\le T^2\) on every such window by increasing the lateness bound. Hence the same equivalence holds after applying \(\mathrm{CountRich}\).

*Coefficient feasibility at fixed \(x\).* The shortened predicate asks for a common \(0\le A\le e^T\) with \(A b(u)\le r(u)-g\) for every \(u\in I\). At \(b=0\) this gives \(r\ge g\). Positive \(b\) gives an upper bound on \(A\), negative \(b\) a lower bound. Test 1 enforces compatibility with the endpoints \(0,e^T\). Comparing each lower bound with every upper bound gives (8) after multiplication by the appropriate signed factors. Conversely take
\[
 A=\sup\Big(\{0\}\cup
 \{(r(u)-g)/b(u):u\in I,\ b(u)<0\}\Big).
\]
Test 1 bounds the nonempty set above by \(e^T\). Tests 1 and 2 make every positive-slope bound an upper bound of that same set, including when there are no negative slopes. Thus this one \(A\) works simultaneously for the whole interval. The tests themselves never divide by a near-zero value. Both constant-sign and vanishing cases are included.

*Restoring the missing tail.* The full predicate implies the shortened predicate by restriction. In the converse direction choose the single coefficient just constructed and denote \(D(u)=r(u)-A b(u)\). At the common endpoint \(u=U(T)\), (7) gives
\[
 R_M(x)\le Cw+D(U(T))\le Cw+e^{-T}.
\]
For every \(u\in[U(T),T^2]\) the **same** \(A\) then satisfies
\[
 R_M(x)-D(u)\le Cw+2e^{-T}\le (C+2)w,
\]
because \(e^{-T}=x^{-10^6}\le w\). The original shortened portion also satisfies this relaxed bound. Given any requested lateness \(B\), raise it to include the threshold of (7) for this fixed prime and the elementary scale inequalities. The resulting entire first window \([Y,Y^{3/2}]\) uses the same \(d,C+2\) with one \(A_x\) chosen before all \(u\) at each \(x\). In the reverse direction restriction preserves \(C\). The equivalence is for the existential-amplitude predicate. It does not assert equality with the same prescribed amplitude at every finite \(x\).

The endpoint argument also gives \(R_M(x)\le(C+1)x^{-1/2+s}\) on the shortened-test windows. Thus on each such first window the positive-part energy is bounded by
\[
 \int_Y^{Y^{3/2}}(R_M(x)_+)^2\,dx
 \le\frac{(C+1)^2}{2s}(Y^{3s}-Y^{2s}).
\]
This is a conditional consequence of the two tests. It retains the full first window and the same prime. For \(\kappa>0\), \(s=\kappa/4\) would suffice for the energy exponent if the required rich population were proved.

## 6. What remains

- **Mathematical result on paper.** Published progression bounds suffice for the two fixed moduli. Sections 2–5 give explicit eventual witnesses, a direct centering calculation, a late interval on which every coefficient works and a reduction of the remaining balanced target.
- **Open arithmetic.** Prove tests 1 and 2 on entire cofinal first windows for a sufficiently rich set of allowed primes at every positive \(s\). The VK envelope alone at \(u=T\) decays like \(\exp(-o(T))\), while \(x^{-1/2+s}=\exp(-(1/2-s)T/10^6)\) for \(0<s<1/2\). It therefore supplies no such first-scale power saving. No claim follows here for a fixed linear time such as \(24T\), the full S1/S2 problem, Family 003, C1 or RH.
- **Formal proof.** A Lean implementation could use the published all-class theorem [K] once formalized, or prove the zero-free bound [H] and the contour estimates above. The existing conditional receiver can then consume the two actual APVK instances. A formal proof independent of the retained M51 diagonal argument would additionally need the limit in (5) and the transfer (6)–(7), followed by the order and quantifier argument of §5. Preserve the independent expected statements, proof origins, compiler pins and historical receipts. Introducing the literature result as an axiom would leave the independent formal input missing.

## Finite checks

The accompanying `GWIN_checks.py` verifies six rational inequalities or identities used in the constants. It also compares the two tests of §5 against direct interval feasibility on 356,265 synthetic rational systems with zero through four sample rows, including zero and opposite slopes. Both normal and optimized Python runs agreed in every case, with 141,386 feasible systems. These checks cover arithmetic and signs. They give no evidence of a rich prime population.

## Sources

- **[K]** D. Koukoulopoulos, *Pretentious multiplicative functions and the prime number theorem for arithmetic progressions*, Compositio Mathematica 149 (2013), 1129–1149. [Author PDF, Theorem 1.1 on p. 2](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf#page=2) · [Publication](https://doi.org/10.1112/S0010437X12000802).
- **[H]** T. Khale, *An explicit Vinogradov–Korobov zero-free region for Dirichlet L-functions*, Quarterly Journal of Mathematics 75 (2024), 299–332. [Theorem 1.1, equation (1.2) on p. 1](https://arxiv.org/pdf/2210.06457#page=1) · [Publication](https://doi.org/10.1093/qmath/haae010).
- **Additional prime-only comparison.** J. Thorner and A. Zaman, [Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878#page=3), with the exceptional real character term retained. The proof above uses [K] or [H] directly.
