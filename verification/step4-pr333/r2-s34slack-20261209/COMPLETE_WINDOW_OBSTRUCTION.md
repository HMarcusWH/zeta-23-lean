# R2-05: complete-window obstruction despite tails and a signed selector

## Status and scope

This is a rigorous analytic countermodel to a proposed inference, not a
counterexample to the arithmetic `primeError`, the frozen supplier, or the full
project `IsPolar` contract. The proof below is mathematical; it is not claimed
to have been checked by Lean. It is separate from the actual-data tolerance
extension in `BalancedTolerance.lean`.

A six-root Lean candidate is supplied in `CompleteWindowCountermodel.lean`,
with independent literal expectations committed before its proof source. It
remains `CANDIDATE_UNCOMPILED / BLOCKED_ENVIRONMENT`. The executor went offline
during the local write, so the final candidate and consumer were first
preserved as GitHub blobs. After executor recovery they were restored locally
and checked byte-for-byte against those blobs. Actual project compilation
remains blocked before the candidate: the frozen Common.Definitions import
requires the complete Mathlib umbrella, and no usable Mathlib.olean is present
in the available partial dependency caches. This is a dependency-availability
block, not a mathematical rejection. The Gamma certificate in Section 5 is a
paper proof and is not among the six proposed Lean roots.

The definitions used are the exact quantifiers in
`Zeta23/Step4Compression/Common/Definitions.lean` and
`Zeta23/Step4Compression/Analytic/GWIN/FixedPrimeTail.lean` at
`89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4`.

For x>0 define

\[
 R(x)=x^{-1/8}\sin^2(\pi\log x),\qquad S(x)=0.
\]

Values at x<=0 can be set arbitrarily. Every evaluation used below has x>0.
Let t(x)=10^6 log x. These two fixed functions have the following properties.

1. Both have an eighth-power absolute tail, with constant 1.
2. They satisfy the exact signed second-scale selector for every T>=2 and
   every A in [0,exp T]. The witness u may even be chosen independently of A.
3. For every s>0, the actual generic residual `balancedResidualAt R S 1 s x`
   holds at a cofinal set of first-scale points, with the same coefficient
   A=0 at every one of them.
4. For every 0<s<3/8 and every fixed C>0, **every sufficiently late complete
   [Y,Y^(3/2)] window contains a point where `balancedResidualAt R S C s x`
   fails for every allowed coefficient**.

Thus smoothness on the positive axis, an eighth-power tail, a correct signed
selector, and arbitrarily late isolated balanced points do not imply the
required complete first-scale windows. This identifies a genuinely missing
window-formation input. It does not show that the actual arithmetic input is
unobtainable.

## 1. Tail and signs

For x>0, 0<=sin^2(pi log x)<=1, so

\[
 0\le R(x)\le x^{-1/8}.
\]

Consequently |R(x)|<=1*x^(-1/8), and |S(x)|=0<=1*x^(-1/8), for all x>=1.
These are stronger than the required eventual eighth-power estimates.
The functions are smooth on (0,infinity).

## 2. A signed selector with one scale for all coefficients

Fix T>=2 and let u=ceil(T), viewed as a real number. Then

\[
 T\le u<T+1\le T^2.
\]

Since log(exp u)=u is an integer, sin(pi*u)=0. Thus R(exp u)=0 and
S(exp u)=0. For every A in [0,exp T],

\[
 R(e^u)-A S(e^u)=0\le e^{-T}.
\]

The order here is stronger than the frozen selector: T fixes u, and this one u
works for every A. In particular there is no hidden coefficient-after-scale
exchange.

## 3. Cofinal isolated balanced first scales

At x_n=exp(n), n a positive integer, R(x_n)=0. Fix C=1, s>0, and A=0. For
every u in [t(x_n),t(x_n)^2],

\[
 R(x_n)-R(e^u)+A S(e^u)=-R(e^u)\le0
   \le x_n^{-1/2+s}.
\]

The coefficient 0 lies in [0,exp(t(x_n))]. For n>=1, x_n>=2, so the positive
s, positive C, and first-scale conditions also hold. The sequence exp(n) is
cofinal. The functions, C, and even A remain fixed as n increases.

## 4. Every late complete window contains a failing point

Fix 0<s<3/8 and C>0, and write

\[
 a=3/8-s>0,\qquad
 Y_0=\max\{e^2,(C+1)^{1/a}\}.
\]

Let Y>=Y_0, put L=log Y>=2, and choose

\[
 k=\lceil L-1/2\rceil,\qquad v=k+1/2,\qquad x=e^v.
\]

The ceiling inequalities give L<=v<L+1<=3L/2. Hence

\[
 Y\le x\le Y^{3/2}.
\]

Because v is a half-integer, sin^2(pi*v)=1 and R(x)=x^(-1/8).
Also x^a>=Y^a>=C+1>C. Multiplication by the positive x^(-1/2+s) gives

\[
 R(x)=x^{-1/8}>C x^{-1/2+s}.
\]

Now consider **any** A in [0,exp(t(x))]. We have t(x)>=2; choose
u=ceil(t(x)). The same calculation as in Section 2 yields
u in [t(x),t(x)^2], R(exp u)=0, and S(exp u)=0. Therefore

\[
 R(x)-R(e^u)+A S(e^u)=R(x)>C x^{-1/2+s}.
\]

For each A there is a violating u; in fact the chosen u is independent of A.
So the existential coefficient in `balancedResidualAt` cannot rescue this x.
Every Y>=Y_0 has a failing x in its complete first-scale window. A fixed C
cannot supply arbitrarily late complete good windows.

## 5. The same example has the complete generic Gamma moment certificate

This strengthens the obstruction beyond the signed selector alone. In the
exact logarithmic variables used by GWIN, put

\[
 E(u)=R(e^u)=e^{-u/8}\sin^2(\pi u),\qquad E_2(u)=0,
 \qquad \rho=25/8,\qquad B=1.
\]

Here 3<rho<4. For every u>=0,

\[
 |E(u)|\le e^{-u/8}\le e^u=B e^u,
 \qquad |E_2(u)|=0\le B e^u.
\]

For every natural k the nonnegative moment integrand is bounded by an
integrable Gamma density:

\[
 0\le u^k e^{-3u}E(u)\le u^k e^{-25u/8}\quad(u>0).
\]

The integrand is continuous, hence measurable. Domination gives integrability
on (0,infinity), and the elementary Gamma integral gives

\[
 \left|\int_0^\infty u^k e^{-3u}E(u)\,du\right|
 \le \frac{k!}{\rho^{k+1}}
 \le \frac{k! B}{\rho^k}.
\]

The last inequality uses rho>=1. All E_2 moments vanish. These are precisely
both clauses of `M51FixedMoments E (25/8) 1` and
`M51FixedMoments E_2 (25/8) 1` in
`Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean`. Its
`m51_gamma_integral` records the same Gamma normalization; using that formula
in this paper argument does not claim that this countermodel has been Lean
compiled.

The older `momentBound E (25/8) t` and `momentBound E_2 (25/8) t` also hold
for every t>=1 by increasing the fixed amplitude from 1 to t. Thus the
countermodel satisfies the common-radius, uniform-in-k, integrable signed
moment package as well as a direct exact signed selector. It still has no
late complete first-scale balanced windows when 0<s<3/8.

This does not assert an `IsPolar` instance or any prime-error origin. It shows
that the generic Gamma-moment package used to obtain second-scale selection
does not itself supply the missing first-scale windows.

## 6. Exact boundary s=3/8

The obstruction is sharp for this example. If s>=3/8, x>=1 and A=0, then

\[
 R(x)-R(e^u)\le R(x)\le x^{-1/8}\le x^{-1/2+s}
\]

for every real u. Hence C=1 supplies all complete first-scale windows in the
large-tolerance regime. Below 3/8, no fixed C supplies even one sufficiently
late complete window. The same absolute-tail exponent therefore genuinely
distinguishes the small-tolerance input from the already available boundary
regime; isolated zeros do not bridge that gap.

## 7. Consequence for the assigned arithmetic route

This example has no asserted connection to actual prime errors or actual
rebased arithmetic data. It establishes precisely that the already listed
generic tail/selector/isolated-point properties are insufficient as a logical
window-formation argument. The remaining arithmetic must rule out such
first-scale oscillatory peaks, or establish complete good windows directly,
with one prime d and one C_d fixed before the horizon.

The actual-data tolerance extension shows that supplying
`CountRich {d | balancedGood s d}` for every 0<s<3/8 suffices for the frozen
all-positive-s target. It does not supply that restricted population.
