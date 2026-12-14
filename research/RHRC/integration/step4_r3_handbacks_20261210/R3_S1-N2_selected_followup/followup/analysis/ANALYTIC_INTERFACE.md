# Fixed selected prime: the actual analytic interface

## Result and remaining estimate

For a prime `d` satisfying the repository's allowed congruence, the quadratic
weight cancels every unramified even prime power. This gives a stronger
source-specific correction than the general residue-class `2 sqrt(x) log(x)`
bound in either R3 GWIN implementation. Writing `H_d` for the actual weighted
higher-prime-power count, the paper calculation below proves

\[
0\le H_d(x)\le x^{1/3}\log x+\tfrac12\log x\qquad(x\ge1).
\tag{1}
\]

Its centered tail has square-integrable decay. In particular, its squared
energy on the entire assigned interval `[Y,Y^(3/2)]` tends to zero, uniformly
in the allowed prime. Prime powers therefore do not account for the remaining
positive-null-tolerance obstruction. The missing estimate concerns the
**centered, quadratically weighted prime-only sum at one selected prime**.
It is not supplied by fixed-modulus VK or by the conditional seven-eighths
contour estimate.

This document is mathematical source analysis. Equations (1) and the tail
bounds below have not been compiled. The new literal Lean fixture and candidate
cover only three algebraic identities for the actual `lambdaClass`. No population
predicate, analytic axiom, or replacement supplier premise is introduced.

## 1. Which GWIN source was authenticated

The requested `R3_GWIN_manifest.json` Library ID resolves to version `0`,
15,309 bytes, and the **alternative** `PrimePowerProgressions` delivery. Its
complete text agrees with the retained peer file except for the terminal
newline omitted by the text reader. The retained raw file has SHA256
`76385b84be00270d62e314ff3ca18f7371b7b4cc7857675c9382977e4b3a100a`.
It does not describe the provisionally selected `ResidueClassPrimePower`
source. The separate identities are:

| Item | Canonical proposed implementation | Alternative manifest implementation |
|---|---|---|
| Source commit | `95054745f3f510d528bde777fab0f15ddb7103bc` | `bd979d45d5fa19747ee43ecaf3194d845619a4f5` |
| Tree | `44e6764aed1714e6679ba40aa0c998f19e922715` | `006302af3e7aded1f94a087426901db7e50f1c42` |
| Module | `GWIN.ResidueClassPrimePower` | `GWIN.PrimePowerProgressions` |
| Source blob | `04ed23bba4941b7521b8eb62fcc6b3a91b0bb834` | `411f6852b214a432a70ddcfa6daccc79798525ac` |
| Source SHA256 | `50e252bd31e1079a6ae70ce3d5fe04e191f1f5e09d75b9ef0aabeb090b45d8dd` | `cbae5683e2f0928ec452fac0eec4840283543e7943bb41884d225a44e9033468` |
| Source size | 4,400 bytes | 4,390 bytes |
| Literal fixture freeze | `82c516d17d5cb4c5f27787761d86d1ab9b8d7c35` | Local `a2e7b4014ce77954071eeb564199c851e6e34153`, as reported by its manifest |
| Authentication performed here | Exact local Git commit, tree, parent, clean working tree, and bytes | GitHub commit/tree and source-blob readback, plus manifest/source hash matching |

The canonical short SHA returned GitHub API 422, while its full local Git
object and clean checkout are present. Its retained publication receipt says
the proposed push was rejected by automatic approval review and was not
retried. Thus local source authentication is established; publication of that
commit is not claimed. The alternative was independently read from GitHub.
No alternate qualification receipt is transferred to the canonical source.

The two files define the same mathematical progression sums with different
names and the conjunctions in a different order. The canonical file separates
nonnegativity and the numerical bound into two roots; the alternative combines
them. Both establish the arithmetic correction and reuse the existing R2
`fixed_power_log_absorption`. Neither proves `FixedModulusAPVK`. The
alternative manifest's reported stock/exact-type/closure successes are not
fresh checks performed in this follow-up, and its repeat and alternate gates
are explicitly incomplete.

The full source receipt, including fifteen assigned-base arithmetic files,
is [SOURCE_AUTHENTICATION.json](sandbox:/workspace/scratch/fa3474df7a83/followup/analysis/evidence/SOURCE_AUTHENTICATION.json).
The retained candidates are
[ResidueClassPrimePower_95054745.lean](sandbox:/workspace/scratch/fa3474df7a83/followup/analysis/evidence/ResidueClassPrimePower_95054745.lean)
and [PrimePowerProgressions_bd979d45.lean](sandbox:/workspace/scratch/fa3474df7a83/followup/analysis/evidence/PrimePowerProgressions_bd979d45.lean).

## 2. The actual scalar error and complete-window energy

Fix `M=18480` and an allowed prime `d`, so

\[
d\equiv9239\pmod {18480},\qquad d\equiv7\pmod8,\qquad (d,M)=1.
\]

The existing source defines the integer-valued Dirichlet character
`chiK d` as the quadratic character modulo the prime `d`; on natural arguments
it is the Legendre symbol. Set

\[
\lambda_d(n)=1_{n\equiv1\ (M)}\Lambda(n)(1-\chi_d(n)),\qquad
A_d(t)=\sum_{1\le n\le\lfloor t\rfloor}\lambda_d(n),
\]
\[
\mu=1/\varphi(M),\qquad
c_d=\Re(\operatorname{logDerivMean}(d,M,1)).
\]

The exact finite formula and its Abel form are

\[
R_d(x):=\operatorname{primeError}(d,M,x)
=\sum_{n\le x}\lambda_d(n)(1/n-1/x)-\mu\log x-c_d
=\int_1^x\frac{A_d(t)-\mu t}{t^2}\,dt-c_d.
\tag{2}
\]

The upper summation endpoint is the actual natural floor. At an integer
cutoff the new kernel term is zero; no half-weight endpoint convention is
needed. These are the existing `primeError_centered_kernel` and
`primeError_centered_integral` identities in
[BoundaryPrimePopulation.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23Arithmetic/Research/Step4Compression/Continuation/BoundaryPrimePopulation.lean).

The governing source is `weightedRamp d x = x * R_d(x)`, and its energy
integrates `(max(weightedRamp d x,0))²/x²`. Since the complete interval is
positive when `Y>=2`, multiplication by `x` cancels exactly:

\[
\boxed{\ E_d(Y)=\int_Y^{Y^{3/2}}(R_d(x)_+)^2\,dx.\ }
\tag{3}
\]

This is the actual normalization, not an ordinary `L²(dx/x)` bound on
`primeError`. It is why a merely subpower-decaying scalar error is too weak
for small energy exponents. The source definitions are in
[PrimeErrorSource.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23/OPICATerminal/Analytic/Weighted/PrimeErrorSource.lean);
the precise endpoint-preserving integral receiver is
[CompleteWindow.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23/Step4Compression/Weighted/CompleteWindow.lean).

## 3. Quadratic parity removes the square contribution

Define the actual prime-only count and its higher-power correction by

\[
\Theta_d(t)=\sum_{\substack{p\le t\\p\text{ prime}\\p\equiv1\ (M)}}
       (1-\chi_d(p))\log p,
\qquad H_d(t)=A_d(t)-\Theta_d(t).
\]

The prime-power support of von Mangoldt and unique prime-power factorization
give the finite identity

\[
H_d(t)=
2\!\sum_{\substack{p\ne d,\ p\text{ prime}\\\chi_d(p)=-1}}
\ \sum_{\substack{k\ge3\text{ odd}\\p^k\le t\\p^k\equiv1\ (M)}}\log p
\ +\ \Big\lfloor\frac{\log t}{2\log d}\Big\rfloor\log d
\qquad(t\ge1).
\tag{4}
\]

Both sums in the first term are finite because `p³<=t` and `p>=2`.
The three local facts behind (4) are specific to the actual source:

1. If `p!=d` is prime, `chiK_cases` gives `χ_d(p)=1` or `-1`, and
   multiplicativity gives `χ_d(p^k)=χ_d(p)^k`. Consequently every even power
   has weight zero. This also makes the exponent-zero term zero.
2. At `p=d`, the character value is zero for every positive power. The
   residue `9239` has order two modulo `18480`: its square is `1`, and it is
   not itself `1`. Hence `d^k` belongs to the class-one sum exactly when `k`
   is even. Each positive even power contributes `log d`.
3. On prime inputs, the allowed congruence excludes `p=d` from class one.
   Therefore the prime term is exactly `2 log p` when `p≡1 (mod M)` and
   `χ_d(p)=-1`, and is zero otherwise.

These use the existing `chiK` definition and `chiK_cases`, not a new character
model. `Zeta23Arithmetic.New.Endgame.PrimeError` already imports
`QuadFieldSplitting` through `PolarLandau`, so those character facts are in its
source cone. The pinned Mathlib facts are `vonMangoldt_apply_prime`,
`vonMangoldt_apply_pow`, and `quadraticChar_sq_one`/`quadraticChar_dichotomy`.
Their relevant project source bytes were matched to the assigned Git blobs in
the source-authentication receipt.

For each fixed unramified `p`, put `K=floor(log t/log p)`. The number of odd
integers `k>=3` with `k<=K` is at most `K/2`. Its weighted contribution is thus
at most

\[
2\log p\cdot\frac{\log t}{2\log p}=\log t.
\]

Only primes `p<=t^(1/3)` occur, and their number is at most `t^(1/3)`. The
ramified term in (4) is at most `(1/2)log t`. This proves (1), with **coefficient
one** on the cubic term. There are three distinct levels of bound:

| Bound | Mathematical basis | Disposition here |
|---|---|---|
| `4 sqrt(t) log t` | Weight at most two times the general Chebyshev prime-power correction | Immediate coarse consequence of the existing arithmetic ingredient |
| `2 t^(1/3) log t + (1/2)log t` | Even-power cancellation but count all possible exponents | Valid looser paper estimate |
| `t^(1/3) log t + (1/2)log t` | Even-power cancellation and count only odd exponents | Sharper paper estimate proved above |

A source implementation that proves only the algebraic identities, or only
the coefficient-two estimate, must not be described as having formally
established the coefficient-one bound.

## 4. Exact centering of the prime-only sum

Set

\[
Q_d(x)=\int_x^\infty H_d(t)t^{-2}\,dt\quad(x\ge1).
\]

Equation (1) proves convergence without APVK or a zero-free hypothesis.
Integrating the two terms separately gives

\[
0\le Q_d(x)\le
\frac32 x^{-2/3}(\log x+\tfrac32)
+\frac12 x^{-1}(\log x+1)
\le 2x^{-2/3}(\log x+\tfrac32).
\tag{5}
\]

In particular `Q_d(1)<=11/4`. The ramified part can even be written exactly.
If `m=floor(log x/(2 log d))`, then

\[
Q_{d,\mathrm{ram}}(x)=\log d\left(\frac m x+
\frac{d^{-2m}}{d^2-1}\right),
\qquad Q_{d,\mathrm{ram}}(1)=\frac{\log d}{d^2-1}.
\tag{6}
\]

This follows by summing `log d / max(x,d^(2j))` over `j>=1`. It records the
actual conductor term instead of hiding it in an unspecified error constant.

Use the corresponding prime-only center

\[
c_d^\theta=c_d-Q_d(1),
\]
\[
P_d(x)=\sum_{\substack{p\le x\\p\equiv1\ (M)}}
(1-\chi_d(p))\log p\,(1/p-1/x)-\mu\log x-c_d^\theta.
\tag{7}
\]

There is an **exact signed identity**

\[
\boxed{\ R_d(x)=P_d(x)-Q_d(x)\le P_d(x)\quad(x\ge1).\ }
\tag{8}
\]

Indeed, the difference of the two finite smoothed sums is
`∫_1^x H_d(t)/t² dt = Q_d(1)-Q_d(x)`. The shift of the constant in (7)
therefore has exactly the displayed sign. No unidentified limiting constant
may be dropped from this step. Equivalently, `Q_d(1)` is the absolutely
convergent sum of `lambdaClass(d,M,n)/n` over nonprime `n`.

From (3) and (8), a prime-only upper bound transfers to the assigned energy
with **no loss**:

\[
E_d(Y)\le\int_Y^{Y^{3/2}}(P_d(x)_+)^2\,dx.
\tag{9}
\]

For completeness, the correction itself satisfies

\[
\begin{aligned}
\int_Y^{Y^{3/2}}Q_d(x)^2\,dx
&\le4\int_Y^\infty x^{-4/3}(\log x+\tfrac32)^2\,dx\\
&=12Y^{-1/3}\left[(\log Y+\tfrac32)^2
+6(\log Y+\tfrac32)+18\right]\longrightarrow0.
\end{aligned}
\tag{10}
\]

For every `Y>=1` this is at most its integral from `1` to infinity, namely
`351`. Conversely, since `P_d=R_d+Q_d` and `Q_d>=0`,

\[
\int_Y^{Y^{3/2}}P_d(x)_+^2\,dx\le2E_d(Y)+702.
\tag{11}
\]

Thus a cofinal bound `E_d(Y)<=C_d Y^κ`, with `κ>0`, yields the prime-only
bound with constant `2C_d+702`; the reverse direction retains `C_d` itself.
The same fixed `d`, the same complete windows, and constants chosen before the
later horizon are retained. This is a quantitative arithmetic reduction at a
fixed prime, not a population selection argument.

## 5. What fixed-modulus APVK actually gives

For S1 alone the needed modulus is `q=18480*d`. The additional modulus `d`
in the GWIN manifest belongs to the two-function second-scale selector; it
is not an extra modulus in the single S1 error `R_d`.

Suppose the unproved Lean input `FixedModulusAPVK(q)` supplies `C_q,c_q>0` and
the reduced-class von Mangoldt estimates. Choose `X_q` as a finite maximum of
the thresholds for the relevant CRT classes. The nonzero quadratic fibers
have total nonnegative weight `d-1`. The zero fiber contributes at most
`(1/2)log x` at this allowed congruence. Therefore, for `x>=X_q`,

\[
|A_d(x)-\mu x|\le(d-1)C_qx
\exp\!\left[-c_q\frac{(\log x)^{3/5}}{(\log\log x)^{1/5}}\right]
+\tfrac12\log x.
\tag{12}
\]

This is the sharpened fixed-prime form of the existing CRT reduction. The
current generic finite-class proof uses a looser constant `(d+1)(C_q+1)`;
both constants are fixed after `d` and before `x`. The precise density is
`1/φ(18480)`, not `1/φ(18480*d)` after summing the weighted fibers.

Starting instead from a prime-only progression estimate, the class-one prime
sum has no ramified-prime term. It has constant `(d-1)C_q`; add the actual
correction (1). An explicit sufficient threshold for absorbing that correction
into one copy of the VK envelope is

\[
\log x\ge\max\{27,(3c_q)^{5/2}\}.
\tag{13}
\]

To check (13), write `u=log x`. Then `log u>=1` and
`c_q u^(3/5)/(log u)^(1/5)<=u/3`; also `1.5u<=exp(u/3)` for `u>=27`.
Since (1) is at most `1.5 exp(u/3)u`, the result follows. Hence the combined
constant can be `(d-1)C_q+1`, at the maximum of the original class threshold
and (13). This threshold calculation is a new application to (1), not a new
claim to have proved the existing generic VK absorption theorem.

The classical input exists in the literature: Koukoulopoulos, Theorem 1.1,
states the von Mangoldt progression estimate for
`q<=(log x)^A`, which covers every fixed `q` eventually, with ineffective
constants. Thorner–Zaman, Corollary 1.4 and Remark 1.5, instead state the
prime-only estimate and retain a possible exceptional-zero term. At fixed
`q`, that term is a strict sublinear power and can be absorbed only after a
`q`-dependent threshold. Neither paper is a Lean proof of the repository's
input. [Koukoulopoulos, Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf);
[Thorner–Zaman, Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878v2).

There is also a separate centering obligation. APVK makes
`∫_1^∞(A_d(t)-μt)/t² dt` convergent, but (2) tends to zero only after proving

\[
c_d=\int_1^\infty(A_d(t)-\mu t)t^{-2}\,dt.
\tag{14}
\]

The current arithmetic transfer uses the existing diagonal M51 signed window
to identify this center. An independent analytic route must prove (14), for
example through the constant term of the exact character Dirichlet series;
it cannot treat convergence of the integral as identification of `c_d`.
See [FixedConductorQuadraticSelector.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedConductorQuadraticSelector.lean).

Even granting APVK and (14), the existing weakening yields, beyond a
fixed-prime threshold,

\[
|A_d(x)-\mu x|\le x e^{-(\log x)^{11/20}}/(\log x)^2,
\quad
|R_d(x)|\le e^{-(\log x)^{11/20}}/\log x.
\]

The second bound follows by integrating the first from `x` to infinity.
For example, after combining constants into `K_d>0`, the algebra in the
existing weakening proof applies whenever `u=log x` is above the original
count threshold and

\[
\log u\le u^{1/20},\quad c_q u^{1/25}\ge4,
\quad u^{11/20}\ge\log K_d,\quad u>1.
\]

All thresholds are chosen after `d`; no uniformity across a moving prime is
asserted. Equation (3) then gives the full-window bound

\[
E_d(Y)\le(Y^{3/2}-Y)\,
\frac{e^{-2(\log Y)^{11/20}}}{(\log Y)^2}.
\tag{15}
\]

This envelope is `Y^(3/2-o(1))`. For every fixed `κ<3/2`, its ratio to
`Y^κ` tends to infinity. That observation does not prove that the actual
energy is large; it shows precisely why this estimate does not certify
`Good κ d` for positive tolerances approaching zero.

## 6. Conditional Family003 bounds and their exact energy exponents

The current `SevenEighthsNonvanishing` premise says that every Dirichlet
L-function is nonzero for `Re(s)>7/8`, apart from the principal pole. The
external source snapshot contains a theorem with that interface. The requested
GWIN manifest records source authentication only for Family003: its target
stock, exact-type, axiom, closure, repeat and alternate checks were not run.
Accordingly it remains an explicit analytic assumption in this analysis.

The current source `primeError_power_tail_of_seven_eighths` shifts the actual
centered error to `σ=43/48`. Its fixed-prime line bound supplies `B_d>=0` and
the proof takes

\[
K_d=B_d/(2\pi)+1,\qquad |R_d(x)|\le K_dx^{-5/48}\quad(x\ge1).
\]

Applying the actual complete-window receiver, with the original amplitude,
gives

\[
E_d(Y)\le\frac{24K_d^2}{19}
\left(Y^{19/16}-Y^{19/24}\right)
\le\frac{24K_d^2}{19}Y^{19/16}\quad(Y\ge2).
\tag{16}
\]

The closed-residue formula is stronger. With `a_j` the actual signed
occurrence coefficients and `B'_d` the `1/16` line constant, its source takes

\[
K'_d=B'_d/(2\pi)+\sum_j|a_j|+1.
\]

Under the same nonvanishing premise, the actual occurrences lie in the closed
strip `Re(ρ)<=7/8`, the coefficient norms are summable, and the source obtains
`|R_d(x)|<=K'_d x^(-1/8)` for all `x>=1`. Therefore

\[
E_d(Y)\le\frac{4(K'_d)^2}{3}
\left(Y^{9/8}-Y^{3/4}\right)
\le\frac{4(K'_d)^2}{3}Y^{9/8}.
\tag{17}
\]

These constants depend on the fixed selected prime and are independent of
the horizon. The respective energy thresholds `19/16` and `9/8` are included;
there is no need to lose the endpoint by absorbing the amplitude into a
slightly larger exponent. Neither range reaches a positive null sequence.
The exact current conditional sources are
[PrimeErrorContourShift.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorContourShift.lean)
and [PrimeErrorClosedEndpoint.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorClosedEndpoint.lean).

More generally, a selected-prime power tail `|R_d(x)|<=K_dx^(-α)`, with
`α<1/2`, yields

\[
E_d(Y)\le\frac{K_d^2}{1-2\alpha}
\left(Y^{\frac32(1-2\alpha)}-Y^{1-2\alpha}\right).
\tag{18}
\]

Thus a null sequence of energy exponents needs decay powers tending to
`1/2`, or a genuinely weaker but suitably small positive-part energy estimate.
A fixed zero-free line at `7/8` cannot achieve that merely by choosing larger
heights, changing constants, or using the deterministic GWIN second-scale
selector.

## 7. The smallest remaining estimate at the selected prime

Given `κ>0`, `b>1/2` and `T>=0`, choose one allowed prime `d` satisfying the
required finite-height twist avoidance. This choice must precede its
constants and its later complete-window witnesses. For that fixed `d`, a
sufficient remaining **arithmetic inequality**, written directly in the
prime-only sum (7), is

\[
P_d(x)\le A_d x^{-1/2+\kappa/3}
\qquad\text{for every }x\ge X_d,
\tag{19}
\]

where `A_d>0` and `X_d` are fixed after selecting `d`. Its consequence is

\[
E_d(Y)\le\frac{3A_d^2}{2\kappa}
\left(Y^\kappa-Y^{2\kappa/3}\right)
\le\frac{3A_d^2}{2\kappa}Y^\kappa
\quad(Y\ge\max\{2,X_d\}).
\tag{20}
\]

Only the one-sided upper in (19) is required. The exact sign in (8) transfers
it to `R_d`. A still weaker sufficient obligation is to establish the
prime-only integral in (9) on cofinally many **whole** power windows, with one
fixed positive amplitude. The finite-height `TwistsAvoid` condition alone
does not provide either inequality at arbitrarily large heights.

For a prescribed positive null sequence `κ_i`, the permissible quantifier
order is `i,b,T`, then `d_i,A_i,X_i`, then every later horizon. No single prime
for all `i` is required by the existing selected-prime target. What cannot
change with the observation horizon is the prime and its amplitude. None of
the authenticated APVK-conversion or conditional Family003 estimates proves
(19) in that range.

The concrete advance here is therefore the exact square cancellation, cubic
higher-power count, and signed centered correction (4)–(10). The genuinely
missing analytic inequality is now isolated in the explicitly centered
prime-only sum, without replacing the selected-prime task by a population
predicate or by an unproved bound on the same integral under another name.

## 8. Feasible literal Lean scope and dependency limit

[ExpectedSelectedPrimePowers.lean](sandbox:/workspace/scratch/fa3474df7a83/source/verification/step4-pr333/r3-s1-n2-selected-20261210/ExpectedSelectedPrimePowers.lean)
contains independent literal expectations for three roots:

| Literal declaration | Arithmetic content |
|---|---|
| `UnramifiedEvenPowers` | `lambdaClass d M (p^(2*k))=0` when `p` is prime and `p!=d` |
| `RamifiedAllowedPowers` | At allowed `d` and positive `k`, the actual term is `log d` for even `k`, zero otherwise |
| `ActualPrimeTerm` | Exact `2 log p` on class-one, Legendre-minus-one prime inputs |

The fixture imports the existing actual `PrimeError` source and expands the
allowed congruence literally. It contains propositions only; no `sorry`,
new axiom, or analytic assumption supplies the cubic bound. It was frozen
before the corresponding candidate was written, at commit
`61f70a556ee3117abb901f43ffe89a22eb7d71a7`, tree
`f8aa8e078d489a7ad2069bc59f80ee726417020b`; its SHA256 is
`f43da723f70dc0e0959ef75acb5923475332cd3e56622cf77d9cc3163fd85b79`.

The candidate is
[SelectedPrimePowerArithmetic.lean](sandbox:/workspace/scratch/fa3474df7a83/source/Zeta23/Step4Compression/Weighted/S1/SelectedPrimePowerArithmetic.lean),
SHA256 `9b2da69033a24834d26e5941d33e16abd929e79289c586a8b69a2c073a312f86`.
It supplies the three public proof bodies and two private algebraic helpers.
An independent static review checked the exact statements, actual character
definitions, prime/power lemmas, parity witnesses and exponent-zero seam.
The [static-review receipt](sandbox:/workspace/scratch/fa3474df7a83/followup/qualification/selected-prime-static-review.json)
records that review and the exact candidate-to-fixture mapping; it is not a
compiler or exact-type-comparator receipt.

These three proofs use finite character algebra and the existing von
Mangoldt prime/power identities. Their mathematical bodies are narrow, but
the actual `PrimeError` import has a substantial arithmetic source cone.
That distinction must remain explicit. A fresh read-only search, including
hidden cache directories throughout the scratch workspace, found no
`PrimeError.olean`, `PolarLandau.olean` or `QuadFieldSplitting.olean`.
The compatible Lean 4.35.0 executable's version probe succeeded; the actual
project import prerequisite is absent. Consequently fixture and candidate
elaboration, exact-type comparison, negative controls and axiom/closure
checks are all **NOT RUN**, rather than failed proof checks. The
[import-profile receipt](sandbox:/workspace/scratch/fa3474df7a83/followup/qualification/selected-prime-import-profile.json)
retains the command and source identities. No new build or cache mutation
was performed. The earlier finite-recurrence fixture timeout has no new
concrete resource diagnosis in this follow-up, so it was not rerun or
repurposed as an arithmetic qualification receipt.

**Admission remains unchanged:** no selected-prime supplier is proved by this
analysis; `proof_acceptance=false`, `independent_supplier_admitted=false`, and
the original unit count is unchanged.
