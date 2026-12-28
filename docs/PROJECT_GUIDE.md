# How the RH arguments fit together

## Two window estimates and two ways to finish

Four of the [seven checked endpoints](../PROOFS.md#seven-checked-endpoints) answer the same question. Given a bound on complete prime-power windows, how can one exclude a zero away from the critical line? Two proofs use a spectral contradiction and two compare energy growth with the distance of zeros from the line.

| How the window bound is proved | Spectral conclusion | Displacement conclusion |
| --- | --- | --- |
| [Compact arithmetic followed by Perron transfer](../Zeta23/RHReference/CompactWindowSource.lean) | [Compact-window spectral](../Zeta23/RHReference/CompactWindowAdapter.lean) | [Compact-window displacement](../Zeta23/RHReference/CompactDisplacementAdapter.lean) |
| [Native transfer from weighted energy](../Zeta23/RHReference/NativeDirect/WindowSupply.lean) | [Route II](../Zeta23/RHReference/NativeDirectWindowAdapter.lean) | [Route III](../Zeta23/RHReference/NativeDirectDisplacementAdapter.lean) |

Read across a row to hold the arithmetic estimate fixed. The [spectral deduction](../Zeta23/RHReference/CofinalEnergyClosure.lean) uses the estimate to control the even and odd detectors together. The [displacement deduction](../Zeta23/RHReference/DirectDisplacementClosure.lean) compares the resulting upper bound with the growth forced by any positive displacement. Read down a column to see how two constructions meet the same [window contract](../Zeta23/RHReference/DirectWindowContract.lean).

Three endpoints use other arguments. [Route I](../Zeta23/RHReference/CompactEnergyAdapter.lean) chooses a fixed strip from the parity comparison and uses Perron transfer at that threshold. It shares the [Alpöge–Claude arithmetic port](../Zeta23Arithmetic/PORT_NOTICE.md) with the four entries in the table. The [tensor argument](../research/S5Transfer/S5Transfer/Tensor.lean) uses OpenAI’s comparison machinery and reaches the critical line by another argument. The [native tensor construction](../research/NativeTensorStep4/README.md) instead applies the comparison to a witness selected from the failure of a native bound.

[Lean and Nanoda checked the first six conclusions](../verification/rh-six/README.md) at [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad) on 27 December 2026. The [seventh check](../verification/native-tensor-step4/README.md) at `2a251714` uses the second of the same two arithmetic lineages. The [verification index](../verification/README.md) links the earlier checks by revision.

[Independent native Step 4](#independent-native-step-4) is the open research direction. The two tensor routes below explain which external arithmetic it would replace.

## Native tensor Step 4

Let $D$ denote the actual displacement supremum. Both proofs use a [strict selector](../Zeta23/OPICATerminal/DisplacementCore.lean) once a failed estimate would force $D>t>0$. The selected zero gives a [witness of frequent excess](../research/NativeTensorStep4/NativeTensor/Witness.lean). The [comparison](../research/NativeTensorStep4/NativeTensor/Compare.lean) fixes the two prices before choosing the admissibility budget. The upper bound supplies $B$. At a sufficiently late excess scale the lower construction supplies $B+1$ for the same data, a contradiction.

* **S5.** If $D\le\varepsilon/2$, the exact long Möbius rate yields a late admissible horizon for both inequalities. Thus failure forces $D>\varepsilon/2$. [S5.lean](../research/NativeTensorStep4/NativeTensor/S5.lean) rules that out and supplies the absolute and contraction targets at order one.
* **C1.** The parity comparison supplies $\delta>0$. Put $t=\min(\delta/12,1/8)$. A violation of the literal ramp envelope forces $D>t$. Excluding it yields an energy bound with exponent $3t<\delta$. [C1.lean](../research/NativeTensorStep4/NativeTensor/C1.lean) obtains both parity bounds at one late aperture for each $n\ge1$ and supplies the original cofinal contract.
* **Terminal.** [Finish.lean](../research/NativeTensorStep4/NativeTensor/Finish.lean) passes C1 to the [generated trial pair](../Zeta23/RHReference/Step123MomentHandoff.lean). The parity comparison proves both cases of its split on $D=0$. Neither supplier assumes zero displacement. S5 and C1 share the witness and comparison, with no logical dependence on one another.

## How the local tensor argument reaches S5

The 26 December build takes a different starting point from the four-step programme below. [Tensor.lean](../research/S5Transfer/S5Transfer/Tensor.lean) fixes the digit prime, scale parameters, automorphism and prices. The arithmetic bound caps the gain by $B$ at sufficiently large scales with excess. The geometric theorem constructs an admissible witness with gain at least $B+1$ at the same scales. This excludes the frequent excess that failure of the critical-line statement would force.

Specializing to the rational field gives RH. The [native rate theorem](../Zeta23/Step4Compression/Native/S5/LongRateComplete.lean) then has limit zero. For any fixed positive order and any positive tolerance, both inequalities hold at the same sufficiently large horizons. [The checked suppliers](../research/S5Transfer/S5Transfer/Closed.lean) specialize to order one and contraction factor zero. The [final-moment proof](RESULTS_AND_FORMALIZATION.md#order-one-s5) has a separate premise.

## Independent native Step 4

**OPEN · 27 December 2026.** Can the project's own arithmetic supply both native bounds before RH, without either the OpenAI tensor comparison or the Alpöge–Claude arithmetic port? The [seventh endpoint](../PROOFS.md#native-tensor-step-4) gives the right contracts to aim for. It still uses OpenAI arithmetic. The proposal below combines the signed sums of [Path A](#the-modern-paths-ad) with the full detector window of Path C.

| Route under investigation | Input to prove | Where it enters |
| --- | --- | --- |
| [Prime ramp](#one-window-for-s5-and-c1) | A one-sided bound on correlations between distinct squarefree classes | Bounds S5 and C1 directly on the same window |
| [Repaired Möbius prefix](#repaired-prefix-alternative) | Simultaneous cancellation in a finite family of signed moments at arbitrarily late levels | Contradicts a specific right zero selected by either failed bound |

These are alternative research targets. Neither adds a checked RH declaration. The reductions are paper arguments awaiting review and Lean formalization. The missing cancellation estimate in each has the strength of RH. In particular, the [existing exact S5 rate](../Zeta23/Step4Compression/Native/S5/LongRateComplete.lean) already takes a cofinal subpower bound at one fixed order to RH. Invoking a prior RH result to obtain that bound would defeat the purpose of this investigation.

### One window for S5 and C1

Start from the [literal prime ramp](../Zeta23/OPICARound6/PrimeDeficit/Source.lean#L66), including every prime power. For the proposed common input, square the full ramp. The current `literalGEnergy` squares its positive part.

$$
G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma)x,
\qquad E(Y)=\int_Y^{Y^{3/2}}|G(x)|^2\,\frac{dx}{x^2}.
$$

For integers $L\ge2$ set $Y=L^2$ and $T=L^3$. Seek $E(Y)\le Y^\eta$ for every $\eta>0$ at arbitrarily large $L$. This single estimate would serve two different purposes.

1. **S5 first.** Set $X=T$, $A=X/\log^2 X$ and $w=\log X-\log A$. Eventually $A\ge Y$. The [order-one background identity](../Zeta23/Step4Compression/Native/S5/LocalVolterra.lean) leaves $e^{-t/2}G(e^t)$ on $[\log A,\log X]$. Use this background in the quotient, then apply Cauchy–Schwarz and [Type I transport](../Zeta23/Step4Compression/Native/S5/TypeITransport.lean) with $\alpha=1/4$. The transport exponent $1/2-2\alpha$ vanishes. The resulting bound is $\operatorname{longStandard}(1,X)\le\sqrt{wE(Y)}+C(1+\log X)w$. For requested tolerance $\varepsilon>0$, take $\eta=\varepsilon$. The power in the first term is at most $X^{\varepsilon/3}$. Absorb the logarithms and the extra 1 to obtain [both order-one targets](../Zeta23/Step4Compression/Native/S5/Targets.lean) at the same $X$.
2. **C1 second.** Obtain $\delta>0$ from the [both-parity comparison](../Zeta23/OPICATerminal/PowerDetectorSupply.lean). Choose $0<\eta<\delta$. Since `literalGEnergy` is at most $E$, the [cofinal receiver](../Zeta23/RHReference/CofinalEnergyClosure.lean) gives normalized error at most $1/n$ after selecting a window beyond the comparison onset and $\exp(n+2)$. Keep both parity witnesses at $\log Y$ and the original quartic cutoff before taking the C1 disjunction.

For a shared window, take the smaller exponent and the larger onset. This route needs only arbitrarily late good windows. It would leave the [generated trial pair](../Zeta23/RHReference/Step123MomentHandoff.lean) downstream of C1 and avoid selecting a zero to establish the arithmetic estimate.

### The signed arithmetic estimate

For $L^2\le x<L^3$ integral let $R_x=\lfloor\sqrt{x}\rfloor$. With the [kernel defined below](#constructing-the-centered-kernel), form

$$
W_T(x)=\sum_{1\le a<c\le R_x}\mu(a)\mu(c)B_T(x/(ac)),\qquad
\mathcal E_L=\sum_{x=L^2}^{L^3-1}\frac{W_T(x)^2}{x^2}.
$$

**OPEN (W).** Prove that for each $\eta>0$ and each $L_0$ there is an integer $L\ge\max(2,L_0)$ with $\mathcal E_L\le (L^2)^\eta$. One may decrease $\eta$ to absorb constants and logarithms.

Here is the proposed reduction. Write $\mu_R$ for the truncation of $\mu$ through $R=R_x$ and $\mathbf 1$ for the constant-one arithmetic function. In Dirichlet convolution, $(\mu-\mu_R)*\mathbf 1*(\mu-\mu_R)$ is supported from $(R+1)^2$ onwards. Thus $\mu=2\mu_R-\mu_R*\mathbf 1*\mu_R$ through $x$. Using $\mu*\log=\Lambda$ gives the finite identity

$$
\sum_{n\le x}\Lambda(n)(x/n-1)-F(x)
=2\sum_{a\le R}\mu(a)H(x/a)
-\sum_{a\le R}\mu(a)^2 B_T(x/a^2)-2W_T(x).
$$

The first two sums cost $O(\sqrt x\log^2(2x))$. The difference between $F(x)$ and the main term $x\log x-(1+\gamma)x$ is uniformly bounded. On a unit cell the ramp varies by $O(\log^2(2x))$ using $\Lambda(n)\le\log n$. Squaring and summing yields $E(L^2)\ll\mathcal E_L+\log^5(2T)$. The unchanged interval and its $x^{-2}$ weight matter here.

**Which terms remain?** For a contributing squarefree pair $a,c$, write $ac=g^2s$ with $g=\gcd(a,c)$ and $s$ squarefree. Let $C_s(x)$ sum the kernel entries in that class. Since $\mu(a)\mu(c)=\mu(s)$,

$$
\mathcal E_L=
\sum_x x^{-2}\sum_s C_s(x)^2+
2\sum_x x^{-2}\sum_{s<t}\mu(s)\mu(t)C_s(x)C_t(x).
$$

The first sum counts every quadruple with square product. There are at most $2^{\omega(s)}\sqrt{x/s}$ pairs in one class, by splitting the distinct primes of $s$ and choosing $g$. Using $4^{\omega(s)}\le\tau_4(s)$ and four harmonic sums gives $\sum_s C_s(x)^2\ll x\log^8(2x)$. Thus the entire first sum costs $O(\log^9(2T))$.

The outstanding theorem is a **one-sided cofinal upper bound on the second sum** with the exponents in (W). Keep the signs through the sum over $x$. Positivity of the Gram matrix alone gives no such upper bound.

### Constructing the centered kernel

Fix $T$ as above. Write $\gamma_T=\sum_{k\le T}1/k-\log T$ and $\alpha=1+\gamma_T$. Set

$$
c=2\sum_{k\le T}\frac{\log k}{k}-(\log T)^2+\gamma_T^2,\quad
b(t)=1-4/t+3/t^2,\quad F_1(t)=t\log t-\alpha(t-1)+2c(1-1/t).
$$

Define $H_1(y)=\sum_{k\le y}[\log k\,(y/k-1)-F_1(y/k)]$ and $Z(y)=\sum_{k\le y}b(y/k)$. New summands enter at zero. Away from the integers,

$$
H_1'(y)=2\sum_{k\le y}\frac{\log k}{k}
+(\gamma_T-\log y)\sum_{k\le y}\frac1k-\frac{2c}{y^2}\sum_{k\le y}k.
$$

Comparing the sums against their integrals gives $c=O(1)$ and $H_1'(y)=O(\log(2y)/y)$ uniformly for $1\le y\le T$. The first two power sums give $Z'(y)=O(1/y)$. To center the weighted integral define

$$
I=\int_1^T H_1(y)\frac{dy}{y^2},\qquad
S=\frac1T\sum_{k\le T}(1-k/T)^2=\frac{(T-1)(2T-1)}{6T^2}.
$$

Integrating term by term gives $\int_1^T Z(y)\,dy/y^2=-S$. Since $I=O(1)$ and $S\ge1/8$, take

$$
F=F_1-(I/S)b,\qquad H=H_1+(I/S)Z,\qquad B_T(z)=\sum_{\ell\le z}H(z/\ell).
$$

The sup norm and variation of $H$ on $[1,z]$ cost $O(\log^2(2z))$. This bounds the difference between $B_T(z)$ and $\int_1^z H(z/v)\,dv$. The latter equals $-z\int_z^T H(y)\,dy/y^2$ by centering, hence has the same bound. This is the source of the uniform polylogarithmic entry estimate used above.

### Finite checks and falsification

**EXPERIMENTAL SIGNAL.** The 27 December investigation checked the finite convolution identity against direct prime-power summation in 1,698 window samples, counting overlaps separately. The following values are rounded from a rational model. The control keeps the squarefree support and replaces each nonzero Möbius sign by $+1$.

| $L$ | Window samples | Pair energy | Square-product part | Cross terms | Positive signs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 0.003604 | 0.003604 | 0 | 0.003604 |
| 3 | 18 | 0.016897 | 0.024852 | −0.007955 | 0.074077 |
| 4 | 48 | 0.018307 | 0.053593 | −0.035286 | 0.301490 |
| 5 | 100 | 0.019095 | 0.074369 | −0.055274 | 0.545455 |
| 6 | 180 | 0.017271 | 0.082166 | −0.064895 | 0.799826 |
| 8 | 448 | 0.013594 | 0.079003 | −0.065409 | 1.221226 |
| 10 | 900 | 0.010658 | 0.067999 | −0.057341 | 1.452291 |

To reproduce the model, use $K=8\,\mathrm{bitlength}(T)$. For each prime $p=2^e u$, $1\le u<2$, replace $\log p$ by $eA_K(2)+A_K(u)$ rounded down to a multiple of $2^{-K}$, where $A_K(v)=2\sum_{j=0}^{K-1}((v-1)/(v+1))^{2j+1}/(2j+1)$. Extend completely additively to integers and by subtraction to ratios. Use these values also at prime powers in the control, with $\Lambda(p^j)$ set to the approximated $\log p$. For $v_k=1-k/T$ and $l_k=\log(T/k)$, use the finite formula

$$
I=\sum_{k\le T}\frac{(\log k+\alpha)(l_k-v_k)-l_k^2/2-cv_k^2}{k}.
$$

On $100\le x<1000$ the positive-sign control cost about 136 times the actual pair energy. This makes it useful for testing any proposed cancellation argument. These checks cover finite algebra. They neither imply a sign for all later cross terms nor prove (W).

### Repaired prefix alternative

A second proposal keeps the [strict zero selector](../Zeta23/OPICATerminal/DisplacementCore.lean) used by the checked route. It replaces the number-field witness and both tensor bounds with the local [repaired prefix](../Zeta23/Step4Compression/Native/ExactPrefixEnergy/Source.lean) and [Mellin detector](../Zeta23/Step4Compression/Native/ExactPrefixEnergy/ZeroDetector.lean). The raw coefficients here use the zero-tail rule.

For $J=4^n$, $n\ge2$, put $m=2n$. Let $P_J$ be the [residual](../Zeta23/Step4Compression/Native/ExactPrefixEnergy/Residual.lean). The two tail repairs give mass $-2$ and reciprocal moment zero. The residual vanishes on $[1,J+1)$ and its Mellin integral at an actual right zero $\rho$ is $1/\rho$.

Let $q(k)$ be the fraction of $m$-tuples in $\{0,\ldots,4J-1\}^m$ whose sum plus $4mJ$ is at most $k$. For $A=2^b J$, $0\le b<\lceil\log_2(8m)\rceil$ and $0\le r<m$, take

$$
V_{b,r}=\frac1A\sum_{k=A}^{2A-1}(1-q(k))
  \left(\frac{2k+1-3A}{A}\right)^r P_J(k).
$$

**OPEN.** For every $\eta>0$ find arbitrarily late common levels $n$ with $\max_{b,r}|V_{b,r}|\le J^{1/2+\eta}$. The proposed opposite bound at each fixed right zero is $\max|V_{b,r}|\gg_\rho J^{\Re\rho}$ eventually. To formalize it, bound the discarded Mellin tail by $m$ discrete summations by parts on the centered periodic divisor terms, then expand the Mellin weight to degree $m-1$ on each dyadic block. A fixed zero permits an onset depending on its height. At $J=16,384$ there are 98 tests. No finite level resolves this quantifier.

### Independence checks

Keep the arithmetic proof in a Lean and Mathlib target separate from the adapters to the current declarations. Audit bodies, types and structural rules as well as imports. A strict claim requires replacing or bypassing the [inherited analytic dependencies](../verification/native-tensor-step4/README.md#source-provenance) too. Check the joint S5 target first, then C1 independently, then the generated pair. Preserve the original cutoffs, the exact statements and the axiom audit. Keep research reductions separate from the seven checked endpoints and from manual admission.

## Historical programme

At the 21 November checkpoint the programme’s independent Step 4 estimates remained open. The [current state](CURRENT_STATE.md) records the later checks of all seven endpoints. The [4 December referee edition](../papers/2026-12-04/master/README.md) presents the spectral and displacement deductions. Manual admission and independent mathematical review remain open.

This guide follows the mathematical source preserved in the
[21 November 2026 historical snapshot](CURRENT_STATE.md#frozen-research-orientation--21-november-2026), including the later arithmetic
frontier and Round 5/6 work. For an individual paper, find its [latest edition](../papers/README.md#latest-editions) and use the
[results and formalization map](RESULTS_AND_FORMALIZATION.md) for its claims. For another
application, use the [component catalogue](REUSABLE_COMPONENTS.md),
[worked examples](EXAMPLES.md) and [reproduction recipes](REPRODUCIBILITY.md).

RH says that every nontrivial zero of the Riemann zeta function has real part
`1/2`. This programme asks what an actual hypothetical zero away from that line
would force, then seeks an independently proved fact that makes those forced
objects impossible. A necessary consequence of a hypothetical zero is progress
in describing the problem; it becomes a contradiction only with an opposing
theorem about the same mathematical object.

Use the [root README](../README.md) for navigation and the
[agent instructions](../AGENTS.md) before changing the repository. This guide
explains the mathematics and its history. Exact declarations and source-bound
compiler evidence control theorem claims; live workflow results control the
status of the checked commit. Historical handovers describe their own checkpoints.
The [mathematical glossary](MATHEMATICAL_GLOSSARY.md) separates modern terminology
from historical labels that reuse the same letters.

## The four steps

A detailed account of these steps is preserved in the
[Round 2 research account, section 3](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#3-what-steps-13-now-contribute).
The numbers describe mathematical roles, not four automatically completed tasks.

| Step | What it contributes | What remains separate |
| --- | --- | --- |
| **1. Fingerprint** | An actual off-line zero gives a detectable, sign-sensitive obstruction, retaining the original source and the zero's multiplicity. | A theorem excluding that obstruction. |
| **2. No-hide** | Canonical scales and witness-generation results prevent the hypothetical zero from escaping every detector. | Positivity of every detector or nonexistence of the zero. |
| **3. Synchronized tracking** | Follow one source lineage through the detector, finite representation, selected state, fields, transformations and quantitative observations. | An independent sign, energy or approximation estimate. |
| **4. Independent contradiction** | Prove a matching restriction that conflicts with what the zero forces. | The independent closing premises are still OPEN. |

```mermaid
flowchart TD
    Z[Hypothetical actual off-line zeta zero] --> F[1. Detect its fingerprint]
    F --> N[2. Produce witnesses it cannot evade]
    N --> T[3. Preserve source, state and quantitative information]
    T --> A[A: complete arithmetic observation]
    T --> B[B: causal approximation obstruction]
    T --> C[C: detector or contact energy]
    T --> D[D: finite neutral parity geometry]
    A --> O[OPEN: independently prove a matching restriction]
    B --> O
    C --> O
    D --> O
    O --> X[4. Conditional consumers yield a contradiction]
```

The diagram organizes the argument. Its arrows are not a replacement for
compiler-derived dependencies or a claim that every proposed bridge is proved.

### What is actually carried through Steps 1–3?

The original source is a specific compact smooth source built from an infinite
box convolution, with fixed scale `1/4096`. Its differentiated sources,
transforms, finite detectors and causal fields have explicit definitions.
Replacing it by a convenient bump or an arbitrary negative matrix changes the
problem. See the [original source specification](../research/RHRC/integration/post290/spec/BUILD_SPEC.md#4-flagship-producer-and-correct-quantifiers)
and [current producer](../Zeta23/ExceptionalZero/Step123OutputProducer.lean).

The [complete output](../Zeta23/ExceptionalZero/Step123CompleteOutput.lean)
assembles statements about one generated packet. Given an actual zero, an
exponent strictly between zero and its horizontal displacement, a requested
phase and any lateness bound, the construction produces a sufficiently late
packet. It is noncomputable mathematical existence, not a program that finds
an off-line zero. The original producer supplies each phase separately;
their apertures need not agree. The [typed complete-output consumer](../Zeta23/RHRC/Step123CompleteOutputConsumer.lean)
checks the assembled statement. The [packet walkthrough](EXAMPLES.md) follows
its inputs, selected outputs and the independent premise still needed by a
Step 4 consumer.

"Same source" does not mean that every vector is equal. Finite approximation,
projection, normalization, ground selection and parity transfer can change a
vector. Each usable bridge must supply its equality, implication or error
bound. The detector, its selected ground and its causal source cannot be
interchanged merely because they arise in one packet.

The follow-up adds actual-source rate theorems. For a fixed source order and
`C > 1`, energy in the window `[T - C log T, T]` has normalized logarithmic
rate `Theta`, the actual supremum of nontrivial-zero displacement from the
critical line. The normalization is `log(1 + energy)/(2T)`.
The [fixed-source theorem](../Zeta23/OPICAFollowup/NativeWindowRate.lean) and
[slow-source extension](../Zeta23/OPICAFollowup/MovingSourceWindowRate.lean)
retain their precise domains. The moving-order schedule must satisfy
`d(T) log(d(T)+2) = o(T)`. This is not permission to vary every parameter freely.

## The modern Paths A–D

The [independent prime-ramp proposal](#independent-native-step-4) connects Paths A and C. The four historical labels below retain their original meanings.

These are alternative directions for Step 4. A successful argument can combine
them, or complete one sufficient route; it does not need to solve every
alternative. The [route account](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#4-the-four-live-closing-obligations)
explains their provenance. The
[Round 2 open-research register](../research/RHRC/integration/opica_round2/OPEN_RESEARCH.json)
retains the source and acceptance requirements.

### Path A: complete signed arithmetic

The target is an upper bound on the actual complete arithmetic observation.
Its signs, repeated-prime products, collision terms, masks and mixed terms
matter. The proved rate identifies the obstruction that this upper must beat.
A sufficiently quiet upper along a cofinal sequence would force `Theta = 0`.
Proving preservation of the rate supplies no such upper.

A bound on one sector of a trace cannot stand for its uncontrolled complement.
An absolute-value bound could suffice if it meets the required exponent for
the unchanged complete object. A separate observation branch seeks actual
nonnegative physical observations and an independently smaller error than the
proved negative-test margin. That branch must pay its source and recovery costs;
it is not automatically the same object as the high-energy observation.

### Path B: source-specific causal approximation

A hypothetical zero gives a positive separation from the range of a concrete
causal convolution operator. The opposing theorem would construct actual
finite approximations whose full residual tends to zero.

Keep two interfaces distinct. The original **B-Y** condition concerns the
original completed input at every positive damping. Repository Round 2 also
constructs a different undamped probe from the delayed original source:
`v = c * jPlus`, `w = a * jPlus`, and delayed dictionary columns derived from
`w`. See [CausalProbe.lean](../Zeta23/OPICARound2/CausalProbe.lean).

The [Gram/residual consumers](../Zeta23/OPICARound2/ProbeGram.lean) show that
a suitable residual limit implies RH. The
[fixed-filter consumer](../Zeta23/OPICARound2/FixedFilter.lean) gives another
sufficient approximation premise without requiring inversion of that filter.
The required sequences remain OPEN. Finite improvement, positive Gram matrices
and a successful regional certificate do not prove the global limit.

### Path C: full continuous contact and original-detector energy

One subroute retains the original detector and its entire Schur complement.
The generated family has an exponential loss lower bound. An independent
smaller upper on that same family would contradict it. A stronger uniform
all-selectors theorem is possible, but must not be mistaken for a necessary
quantifier in every argument.

The full continuous-contact nullsource/exterior-energy construction is a
distinct subroute. Its source is not identified with the original detector.
It requires its own exact energy and forcing adapters. A small inverse alone
does not control a growing forcing vector or the direct complement. The
[original conditional sufficiency theorem](../Zeta23/ExceptionalZero/Step4OutputSufficiency.lean)
keeps the missing complete-source upper explicit.

### Path D: finite pole-neutral first-negative contact

This studies the actual finite canonical Weil form on even and odd carriers
satisfying the pole-neutral constraints. A fixed seed lift gives coordinates
for moving carriers, but it is not an isometry: the positive metric and signed
energy form must both remain in the calculation.

At a first negative transition, the whole kernel, complement, parity ties,
inherited kernels and prime seams matter. A positive semidefinite first derivative can
leave uncontrolled directions on its nullspace. A finite Taylor check is not
a general theorem excluding every outgoing negative germ.

Known controls already reject geometry-only shortcuts and a proposed global
metric-compatible positive transport remainder. These are recorded in the
[Path D audit](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-d--finite-pole-neutral-first-negative-contact).
They do not refute an independently proved restriction using the actual
arithmetic source.

### One concrete Path D argument, including its missing step

Here `L > 0` is the physical aperture and `K` is the finite Fourier cutoff.
The physical carriers are the actual even/odd finite function spaces with
their inherited inner products and boundary/pole-neutral constraints. The
complete canonical form retains the unchanged pole, Archimedean and every
active prime-power contribution. Its corrected source functional also retains
the output removed by neutral compression. A source-only fragment is a
different expression.

The even-to-odd index map `D` is invertible on the stated carriers but generally
nonunitary: it does not preserve the physical norm. Its actual adjoint supplies
the odd orientation. Neither is the embedding that changes the cutoff.
These distinctions appear in [neutral geometry](../Zeta23/CCM/CanonicalPoleNeutralGeometry.lean)
and [corrected intertwining](../Zeta23/CCM/CanonicalPoleNeutralIntertwining.lean).

1. **Assume an actual off-line zero `rho`.** Given any lateness bound `R`,
   [D02](../Zeta23/OPICARound3/CofinalSimultaneousNegative.lean) produces one
   `L > R` and one `K >= 3` with both actual parity forms negative. This uses
   the tail cover, separate cofinality, openness, connectedness and centered
   extension. Separate parity sequences alone would not supply this state.
2. **Take the actual ground energies at that same `L,K`.** In this paragraph
   only, write `alpha` for the even bottom and `beta` for the odd bottom.
   Both are negative. These names do not denote the source multiplier or the
   horizontal exponent used elsewhere. [NativeWitnessCosts.lean](../Zeta23/OPICARound4/NativeWitnessCosts.lean)
   selects genuine ground eigenmodes and proves the exhaustive alternatives.
   A D05 newborn Schur witness need not itself be an eigenvector; its full norm
   is paid before it provides a ground-energy bound.
3. **If `alpha < beta`,** the actual corrected even source on its shifted ray
   at `alpha` equals `1`. If `beta < alpha`, the actual odd pairing on its
   adjoint shifted ray at `beta` equals `1`. These are source equalities under
   the stated strict opposite-spectrum hypotheses, not independent upper bounds.
4. **The desired opposing theorem is still OPEN.** An independent restriction
   making the real part of the corresponding same-state response strictly less
   than `1` would contradict the equality. The weaker negative-ground route
   needs these comparisons only at the actual grounds; the all-ray route asks
   for them on every specified negative shift.
5. **If `alpha = beta < 0`, the strict comparisons do not apply.** A separate
   actual-source shared-negative-ground exclusion is required and remains OPEN.
   Generic source visibility or rank-one transport does not supply it.

The [closure consumer](../Zeta23/OPICARound4/ClosureConsumers.lean) formalizes
this case split. For eventual closure, its threshold is fixed before every
later aperture and cutoff. D02 then contradicts that eventual restriction.
Thus the contradiction mechanism is available conditionally; the independent
arithmetic comparisons and shared-ground exclusion are not proved by assembling it.

## Combining routes without losing the problem

There are proved bridges between some formulations. The original prime-field
L2 condition implies the original completed-input range condition through the
[literal convolution equation](../Zeta23/CCM/NativeCompletedInputRangeOfPrimeLp.lean).
More strongly, [NativeCuts.lean](../Zeta23/OPICARound2/NativeCuts.lean) proves
that the original all-damped L2/integral and all-damped range-closure conditions
are equivalent to RH. It also links `Theta = 0` and complete cofinal quietness.
An equivalence proves logical strength; it does not prove either open premise.

Useful composition must preserve the source, zero, phase, normalization,
history, aperture, cutoff and required quantifier order. It can combine a
proved lower obstruction with an independently proved upper, or transport
an estimate through a proved adapter. It cannot borrow an upper for a different
source, change witnesses between the two bounds, discard a hard mixed term,
or pass from finite composition to a limit without controlling the topology
and accumulated errors.

In particular, the raw and fixed-filter approximation limits are alternative
sufficient premises, not an asserted equivalence of residual norms. Similarly,
a one-shell or single-parity index bound cannot replace a bound on the joint
physical negative space.

## How the OPICA layers fit together

The [preserved upstream Zeta23 account](../UPSTREAM_README.md) documents formal
results on proportions of zeta zeros and their analytic foundations. This fork
adds the RH-directed programme under `CCM`, `ExceptionalZero` and `research/RHRC`.
Those upstream results are foundations, not a proof that every zero is on the line.

Before OPICA, the [post-247 programme](../research/RHRC/routes/R003_ccm_bridge/POST_247_RIEMANN_WEARING_GLASSES_PROGRAM.md)
organized spectral, carrier, source and arithmetic coordinates of one canonical
finite Weil object. Equivalent coordinates expose different useful structures
without creating information. Its historical route already isolated the missing
independent arithmetic/spectral exclusion and identified RH-equivalent targets.

**OPICA** means **Obstruction-Preservation and Independent-Constraint
Architecture**. It formalizes what transformations preserve a detectable
obstruction and what additional information a contradiction would need.
The [original construction](../research/RHRC/integration/opica/paper/OPICA_Paper_Construction_v1_0_2026-10-21.md)
separates local pole/jet information, global energy rates, observation recovery
and limiting arguments. These invariants cannot be identified by their names.

The table is a lineage map. Linked handovers and intake records establish their
own historical source/merge checkpoints; later operational status must be read
from GitHub and the exact checked receipts.

| Layer and historical PR anchor | Mathematical role | Source guide |
| --- | --- | --- |
| Step 1–3 output, [#292](https://github.com/HMarcusWH/zeta-23-lean/pull/292) | Assemble the original detector, finite image, retained state and physical/range evidence on one source lineage. | [Complete output](../Zeta23/ExceptionalZero/Step123CompleteOutput.lean) |
| Original OPICA, [#293](https://github.com/HMarcusWH/zeta-23-lean/pull/293) | Local transport, correction-aware composition, energy rates, observation and range interfaces, with countercontrols. | [Parent guide and accepted merge record](../research/RHRC/integration/opica/README.md), [parent intake](../research/RHRC/integration/opica_followup/PARENT_INTAKE.json) |
| Native follow-up, [#294](https://github.com/HMarcusWH/zeta-23-lean/pull/294) | Actual-source transforms, explicit formulae, window rates, arithmetic masks, co-Poisson measures, zero profiles/jets and force/sampling bridges. | [Continuation guide](../research/RHRC/integration/opica_followup/continuation/2026-10-22/README.md), [later intake context](../research/RHRC/integration/opica_round2/README.md) |
| Repository Round 2, [#295](https://github.com/HMarcusWH/zeta-23-lean/pull/295) | Delayed causal probe, Gram/residual analysis, fixed filtering, source-prefix error budgets and finite certificates. | [Round 2 guide](../research/RHRC/integration/opica_round2/README.md), [its recorded use as Round 3 parent](../research/RHRC/integration/opica_round3/README.md) |
| Round 3, [#297](https://github.com/HMarcusWH/zeta-23-lean/pull/297) | Simultaneous parity negativity, local negative frames, first common cutoff and regular/resonant newborn source witnesses. | [Round 3 guide](../research/RHRC/integration/opica_round3/README.md), [recorded Round 4 parent](../research/RHRC/integration/opica_composition/README.md) |
| Round 4, [#298](https://github.com/HMarcusWH/zeta-23-lean/pull/298) | Governed bounded deduction, signed spectral/source budgets, observation/index support, conditional closure consumers and independent finite probes. | [Mathematical guide](../research/RHRC/integration/opica_round4/README.md), [integration handover](../research/RHRC/integration/opica_round4/INTEGRATION_HANDOVER.md) |
| November arithmetic frontier | Exact moment slices, source-column bounds and finite certificates, followed by a zero-strip rate ladder and RH equivalences for the stated slice contracts. | [Frontier guide](../research/RHRC/integration/opica_round4/arithmetic_frontier/README.md), [12 November handover](../research/RHRC/integration/opica_round4/arithmetic_frontier/HANDOVER_2026-11-12.md), [rate ladder](../Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean) |
| Round 5 parity bridge | The moment-shift range/kernel identity, exact seed dimensions and short exact sequence. | [ParityMomentBridge.lean](../Zeta23/OPICARound5/ParityMomentBridge.lean) |
| Round 6 finite arithmetic | Native-cell source identities, signed selector costs, parity-deficit products, shell geometry and finite stopping duality; paper routes retain their separate growing-horizon obligations. | [Round 6 guide](../research/RHRC/integration/opica_round6/README.md), [typed finite audit](../Zeta23/OPICARound6/PrimeFactorPaths/Verify.lean) |

These layers add reusable mathematics; later layers do not silently replace
the original contracts. The original facade, follow-up facade, later round
facades and audit/validation modules have different import roles.

### Three naming systems that must stay distinct

The follow-up paper has internal **Round 1 / Round 2** result groups. Those
groups belong to the `OPICAFollowup` paper and specification; they are not the
later repository namespace `OPICARound2`. The dated continuation **Stages** are
implementation and evidence checkpoints inside the follow-up campaign, not
new mathematical rounds or levels of progress toward RH.

Modern **Paths A–D** also differ from legacy CI **Tracks A–D**, historical
4A/4B/4C campaign labels and the October 12 requirements' track vocabulary.
In particular, a green legacy Track D job does not prove the modern Path D
no-exit target. The [taxonomy warning](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#23-a-naming-trap-to-avoid)
is part of the source audit, not a cosmetic naming preference.

## What the parity and source layers make possible

Round 3 strengthens separate parity cofinality to simultaneous negativity at
one aperture and cutoff, using the tail cover, openness, connectedness and
exact embeddings. It then supplies local continuous negative frames and
exhaustive regular/resonant newborn transitions. These are stronger necessary
consequences of a hypothetical zero, not contradictions. The
[Round 3 register](../research/RHRC/integration/opica_round3/OPEN_RESEARCH.json)
preserves the missing sign and limit estimates.

Round 4 selects genuine ground eigenmodes without identifying them with Schur
witnesses, retains normalization costs, groups spectral data by eigenspace,
and exposes the full arithmetic discrepancy and observation budgets. Exact
identities and bounds in terms of source costs do not independently make those
costs small. The [mathematical contracts](../research/RHRC/integration/opica_round4/MATH_CONTRACTS.json)
record proved support, partial support and open leaves separately.

The [closure consumers](../Zeta23/OPICARound4/ClosureConsumers.lean) offer
alternatives: eventual restrictions on actual resolvent rays, weaker
restrictions on actual negative grounds, or direct no-simultaneous-negativity.
The strict comparison branches require separate shared-negative-ground
exclusion. The [joint-index consumer](../Zeta23/OPICARound4/NativeJointIndex.lean)
offers another sufficient premise on the full physical negative space.
Thresholds must be chosen before the apertures and cutoffs they govern.
None of these premises has been independently established.

The regular-cell programme remains incomplete. It is one possible method,
not a prerequisite for every direct or ground-restricted route. Its unresolved
selection, nonidentity, singular, shared-ground and uniformity issues remain
visible in the [integration handover](../research/RHRC/integration/opica_round4/INTEGRATION_HANDOVER.md).
These paragraphs describe those consumers' stated scopes. Later selected-packet
results have their own assumptions and quantifiers; the
[result-level supersession map](RESULTS_AND_FORMALIZATION.md) identifies where
a later manuscript strengthens an earlier boundary.

## The final arithmetic frontier

### Moment slices and the rate ladder

The November frontier restricts the actual finite form to specified even and
odd moment slices at the original detector's quartic cutoff. A slice lower
bound controls every vector in that slice using its physical norm. A favorable
value on one trial vector is a different statement.

The source provides four RH equivalences in
[ZeroFreeFloor.lean](../Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean):

| Contract | Exact kind of lower bound | Quantifier that matters |
| --- | --- | --- |
| C1 | Vanishing-error bounds at the literal quartic detector cutoff | For each required accuracy/horizon, one sufficiently late aperture; one parity covers its entire slice |
| SB | One uniform semibound on cofinally many apertures | The floor is fixed before the horizon; parity may vary between apertures, not between vectors |
| PG | A polynomial error bound in one fixed parity | One constant and natural exponent, then every sufficiently large aperture |
| SE | A subexponential error bound in one fixed parity | Parity is fixed before every positive rate; each rate has its own eventual bound |

The corresponding declarations are
`riemannHypothesis_iff_cofinal_moment_slice_bounds`,
`riemannHypothesis_iff_cofinal_moment_slice_semibounded`,
`riemannHypothesis_iff_fixed_parity_polynomial` and
`riemannHypothesis_iff_fixed_parity_subexponential`. Their definitions are in
[MomentSlices.lean](../Zeta23/OPICARound4/ArithmeticFrontier/MomentSlices.lean),
[CofinalSemiboundedClosure.lean](../Zeta23/OPICARound4/ArithmeticFrontier/CofinalSemiboundedClosure.lean)
and [GrowthClosure.lean](../Zeta23/OPICARound4/ArithmeticFrontier/GrowthClosure.lean).

The same module gives a graded statement: for `a >= 0`, confinement of every
nontrivial zero to displacement at most `a` is equivalent to each fixed-rate
slice bound at every rate strictly above `a`, separately for either parity.
The strict rate margin matters. The repository supplies the unconditional
rates above `1/2` from its strip bound; these adapters do not supply an improved
zero-free strip. Its delay and fractional-scale descent equivalences likewise
retain their displayed cost-profile and parameter hypotheses.

This makes the logical strength of several proposed “last estimates” explicit.
A proof of one of the RH-equivalent lower bounds would close the route. Proving
that equivalence has not proved the lower bound.

### The parity-moment exact sequence

[ParityMomentBridge.lean](../Zeta23/OPICARound5/ParityMomentBridge.lean) multiplies
centered coefficients by their centered index. On the fixed seeds, the resulting
odd-to-even map is injective and its range is exactly the kernel of the center
coordinate. For `K >= 4`, center evaluation is surjective, giving the short exact
sequence recorded by `fixedMomentParityShortExact`.

The two seed dimensions are `K - 3` and `K - 4` for `K >= 2`, with natural-number
subtraction. Thus there is one extra complex direction on the even side in the
short-exact-sequence range. The coordinate maps to the physical moment slices
are invertible and generally nonunitary. The exact sequence identifies algebraic
structure; it does not transfer the sign of the energy without a metric-aware
argument. The file lives under `OPICARound5`, while its declarations remain in
`Zeta23.OPICARound4.ArithmeticFrontier`.

### Round 6: from finite identities to the signed upper

Round 6 moves the arithmetic question onto native cells and complete terminal
shells. Its finite modules retain the actual rough squarefree labels, both
signs, selector removals and the partners consumed by those removals. A
complete stopping cut partitions the relevant tree; choosing convenient cells
alone does not provide that partition.

One reusable part can be understood without zeta. For real centered counts
`e,o`, write `[x]+ = max(x,0)`. The
[parity-deficit theorem](../Zeta23/OPICARound6/PrimeFactorPaths/ParityDeficitProduct.lean)
proves

$$
0 \le [e-o]_+^2-4[e]_+[-o]_+ \le (e+o)^2.
$$

The coefficient four is forced, and the remainder estimate sums with arbitrary
nonnegative finite weights. It compares positive signed energy with the product
of an even excess and an odd deficit, paying for the total count discrepancy.
It is a finite algebraic theorem; it does not assume or prove a prime-distribution
estimate. [StoppingAlgebra.lean](../Zeta23/OPICARound6/PrimeFactorPaths/StoppingAlgebra.lean)
then identifies the existence of a complete low-cost stopping cover with a
finite value bound, and failure of such a cover with a high-path alternative.

A concrete reading route follows these objects:

1. Read the finite count identity and its nonnegative-weight hypothesis.
2. Use [NativeCells.lean](../Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean)
   and [NativeFullTransfer.lean](../Zeta23/OPICARound6/PrimeFactorPaths/NativeFullTransfer.lean)
   to identify the arithmetic labels, selected population and complete removal
   cost at the finite state.
3. Read [NativeGeometry.lean](../Zeta23/OPICARound6/PrimeFactorPaths/NativeGeometry.lean)
   and [NativeStoppingCost.lean](../Zeta23/OPICARound6/PrimeFactorPaths/NativeStoppingCost.lean)
   for the native shell and stopping interfaces.
4. Follow the [paper reductions](../research/RHRC/integration/opica_round6/README.md)
   from those finite quantities to the growing-horizon source criterion.
5. Locate the independent arithmetic upper and the full paper-route validation
   separately in the [constraint register](../research/RHRC/integration/opica_round6/CONSTRAINTS.json).

On the survivor route the missing upper controls the complete weighted squared
positive survivor charge on all whole terminal shells, at arbitrarily late
native cutoffs for each requested positive tolerance. Constants are fixed before
the lower horizon. The opposed-product and nested-cut routes use their own
specified population, normalization and allowed choices. These are alternatives;
an estimate for one modified statistic cannot be silently used for another.

The register labels their independent inputs `ACTUAL_UPPER`,
`P303_OPPOSED_PRODUCT_UPPER` and `N20_JOINT_ARITHMETIC_UPPER`.
`PAPER_ROUTE_VALIDATION` is the separate obligation to formally validate the
complete growing-horizon transfer. The finite Lean algebra, paper reductions
and finite arithmetic replays each contribute useful evidence, but none supplies
both of those open inputs. The [worked examples](EXAMPLES.md) give smaller
finite illustrations before returning to the native arithmetic.

## What failed, and what would justify reopening it

Failure records identify the inference that failed and the assumptions it
preserved. A synthetic countermodel is not an actual zeta counterexample.
A logical-strength audit is different again: it can show that a proposed
"smaller lemma" already asks for all of RH.

| Proposed shortcut | Recorded obstruction | What a replacement must supply |
| --- | --- | --- |
| Geometry and positive prime-shaped data alone exclude negative contact. | The [Path D audit](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-d--finite-pole-neutral-first-negative-contact) retains a coherent modified-prime crossing. Round 4 also labels its [modified-q2 probe](../research/RHRC/integration/opica_round4/source_evaluator.py) explicitly non-zeta. | A property of the unchanged actual arithmetic, absent from the modified control. |
| Nonunitary rank-one intertwining is a positive Hermitian rank-one update. | `NONUNITARY_PSD_RANKONE_FALSE` in the [exact control register](../research/RHRC/integration/opica_round4/COUNTERMODEL_REGISTER.json) preserves Hermitian operators and invertible transfer but defeats that inference. | Retain the actual metric, adjoint orientation and signed terms. |
| Corrected source alone has zero opposite-kernel projection on a newborn witness. | The [same-newborn rational control](../research/RHRC/integration/opica_round3/tests/test_source_evaluator.py) makes only the whole transferred operator-output-plus-source expression compatible. | Keep the complete output, or separately prove a condition that removes it. |
| Positive finite Grams, decreasing errors or strong residual convergence imply residual zero. | `STRONG_LIMIT_NONZERO` in the [executable control bank](../research/RHRC/integration/opica_composition/countermodels.py) converges to a nonzero residual. The [Round 2 registry](../research/RHRC/integration/opica_round2/CONTROL_REGISTRY.json) retains stationary-residual and finite-limit warnings. | An actual zero-limit estimate, not convergence to an unspecified projection. |
| Transfer data or a positive observed measure sees every negative ground. | `SHARED_INVISIBLE_NEGATIVE_GROUND` and `HERGLOTZ_INVISIBLE_NEGATIVE_GROUND` in the [control register](../research/RHRC/integration/opica_round4/COUNTERMODEL_REGISTER.json) retain a negative mode invisible to that observation. | A source-specific visibility or shared-ground exclusion theorem. |
| Renaming an equivalent terminal condition makes it independent sub-RH progress. | [NativeCuts.lean](../Zeta23/OPICARound2/NativeCuts.lean) and the [post-247 audit](../research/RHRC/HISTORICAL_ROUTE_AUDIT_POST_247_RECONCILIATION.md) expose exact RH-strength conditions. | A genuinely proved new input; an equivalence alone establishes no closing premise. |
| Averaged-origin control bounds the required fixed origin with no extra cost. | The [earlier-constraints map](../research/RHRC/integration/opica_round6/DRIVE_RESEARCH_MAP.md#averaged-variance-and-the-fixed-arithmetic-origin) records the failed constant-one transfer. | A proved fixed-origin estimate or a valid, quantitatively priced transfer. |
| Recurring negative instants provide the required negative window integral. | The [duration analysis](../research/RHRC/integration/opica_round6/evidence/step4-correlation-2026-11-19/README.md) separates recurrence from the needed interval width. | Control on duration and the complete signed integral with the stated cutoff. |
| A favorable cofinal scalar subsequence meets an all-late scalar bound. | The [native residual account](../research/RHRC/integration/opica_round6/evidence/step4-native-residual-2026-11-19/CURRENT_STATE.md) explains why its scalar can be small infinitely often even under an off-line zero. | The actual quantifier of the selected criterion; cofinal and eventual bounds are not interchangeable. |
| Deleting matched targets leaves the old source unchanged. | [Survivor cofactor pairs](../research/RHRC/integration/opica_round6/evidence/step4-parity-deficit-2026-11-20/SURVIVOR_COFACTOR_PAIRS.md) and [paid partner graphs](../research/RHRC/integration/opica_round6/evidence/step4-nested-cuts-2026-11-20/PAID_PARTNER_GRAPHS.md) retain spent partners and the full complement. | Account for all removed rows and partners on the same population before bounding its residual charge. |

An unobserved eigenmode stays unobserved under its iterates; an arbitrary
vector in an instantaneous observation kernel need not. The control bank
preserves this distinction too. Do not turn a scoped invisibility result into
a statement about every vector in the kernel.

The [dead-route ledger](../research/RHRC/DEAD_ROUTES.md) requires a revival to
identify which blocking premise changed and why the change matters. The
[post-247 reconciliation](../research/RHRC/HISTORICAL_ROUTE_AUDIT_POST_247_RECONCILIATION.md)
illustrates a legitimate narrowing: global monotonicity remained false, while
local contact/seam reasoning became worth revisiting with stronger interfaces.
Rerunning a counterexample without changing its mathematical premise is not
that kind of revival.

## Where further information would matter

The [signed correlation estimate](#the-signed-arithmetic-estimate) is the immediate target for the independent route. A useful next test separates common factors and near-equal products while retaining both signs until after the sum over the full window.

The existing work points to concrete open tasks: a complete signed arithmetic
upper, a genuine raw or fixed-filter approximation limit, a source-matched
detector/contact energy upper, or an actual-source restriction excluding the
finite negative configurations. Round 4's discrepancy formula makes the joint
arithmetic, variation and inverse-gap costs explicit. A bound for an externally
fixed test cannot be substituted for that selected moving family.

These are research directions already identified by the project, not new
claims from this guide. Consult the [closure-obligation register](../research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json)
and [post-green record](../research/RHRC/integration/opica_round4/POST_GREEN_RESEARCH.json),
then the [final Round 6 route account](../research/RHRC/integration/opica_round6/README.md)
and [result-level map](RESULTS_AND_FORMALIZATION.md), before choosing a theorem target. Preserve the known countermodels and test
any proposed restriction on boundary, shared-ground and modified-source cases.

For both readers and agents, the decisive distinction is the exact statement:
**PROVED** requires its checked declaration and dependencies; **DERIVED** is a
stated consequence awaiting its own formalization; **LEAD / HYPOTHESIS** is a
route to investigate; **EXPERIMENTAL SIGNAL** is scoped numerical evidence;
**OPEN** is not established. Supporting proof, finite certification, complete
release acceptance and independent review each need their own evidence.
