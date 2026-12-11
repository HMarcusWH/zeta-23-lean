# R3-06 follow-up: what the authenticated R3-05 grid actually supplies

## Finding

The R3-05 delivery supplies an actual, one-sided interpolation inequality for `primeError`. It supplies no small positive-tolerance sample estimate, no selected prime with that estimate, and no fixed-cutoff recurrence estimate. Consequently it does not discharge `I333.S1.SELECTED.TARGET`, including at any of the requested tolerances `κ_i = 1/(i+1)`.

For S1, the useful interface is the bare arithmetic transport root. Passing through the balanced-window equivalence would add an unnecessary absolute-tail premise and a retained selector dependency. A direct positive-part, weighted grid-square estimate suffices for the actual S1 energy. Section 4 derives a concrete such inequality, with an explicit interpolation cost and a coarser sufficient grid than the pointwise grid. It also writes the samples as prime-only finite sums with the exact fixed centering correction, using the independently derived higher-prime-power estimate. **The arithmetic bound on that grid-square sum is still missing.** No new population definition or equivalent supplier theorem is claimed here.

This document records read-only research and paper derivations. No governed source, compiler cache, frozen statement, or peer branch was edited. The peer's six grid-related roots remain donor-reported `CANDIDATE_UNCOMPILED`; source authentication is not proof qualification.

## 1. Peer authentication

The saved manifest was read from Library ID `libfile_fde3_f-8a09fff77a4081918fe1e66e7a6b6ee2_00af08e4a64c81918401dfc34ef8944e`, version `0`, 130289 bytes. Its matching original local delivery is present at `/workspace/scratch/b2a1d54d1f2c/delivery`. This avoided downloading the evidence archive.

The complete handback, manifest source identity, actual source bodies, grid-size source, mathematical derivation, and delivery receipt were inspected. The local donor repository at `/workspace/scratch/b2a1d54d1f2c/repo` has precisely the head and tree declared in the manifest, with no working-tree modification in the three inspected grid paths.

| Identity | Authenticated value |
|---|---|
| Assigned common base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| R3-05 donor head | `a000f1c1bb401191f9cbc6fa5ba663da17d321f8` |
| R3-05 donor tree | `f6369cf4dc1007f4ce176d494dc887fead109bf2` |
| Donor branch | `research/step4-r3-s34slack-20261210` |
| Publication at delivery | Local branch with portable patch and bundle; not pushed |
| `ActualClippedGrid.lean` Git blob | `a2578f14cb76b172d25d42ceb0594dc4b7abaacf` |
| Its SHA-256 | `1e24899ab0a4258a24121f293f4aa5aeaaed64c277ff2527535ec12c0c9413fb` |
| `ClippedGridSize.lean` Git blob | `42337ab9f95610ab41c53fbe2cd78420e08035f1` |
| Its SHA-256 | `97d1928a7dee2bec61231ac2a3b8694b17474ef43264a12aadb1d91c7c685af5` |
| `ACTUAL_CLIPPED_GRID_DERIVATION.md` Git blob | `a0dc17f494d8559b67136c69a8e614ee5b9b4e04` |
| Its SHA-256 | `0d5d7845096899d589397b340d8336bd06b048f09aab5c0484dd7f7f2a967600` |
| Complete handback SHA-256 | `489269f7e156e0531067e3ba71ca5ea8bd53f0fba58d35a9562110b181434fb5` |
| Complete manifest SHA-256 | `307f6254f67b7159eb6482db6f3c5a6863395d9cc75955f0dd26f5b5f18d4d5a` |

The two source paths are under `Zeta23Arithmetic/Research/Step4Compression/S34Slack/`; the derivation is under `verification/step4-pr333/r3-s34slack-20261210/`.

The donor reports ten new roots in total, zero new candidate roots compiled, and both original S34S.08 suppliers open. The grid fixture had a documented implication/equivalence-parenthesis correction after source drafting but before compilation. Its pre-correction bytes were retained. No actual candidate proof closure, repeat, independent dependency reconstruction, or alternate check was reported. These are historical donor dispositions, not a new qualification in this follow-up.

Primary delivery references: [R3-05 handback](https://docs.google.com/document/d/1ntBjZDeD31crXclxzE78hiNyzpruyTkU/edit), [R3-05 manifest](https://drive.google.com/file/d/1-RPCEQG0f8_ICrYnNrNsCuzChaoFlaFb/view), and [portable source patch](https://drive.google.com/file/d/17spmoeqkP3uF7gS4UMxLjeCe9VfkAPXg/view). The unpublished donor head is not represented as a public GitHub commit link.

## 2. The actual source interface and its limits

Write `R_d(x) = primeError d 18480 x` and `φ = φ(18480) = 3840`.

The root `primeError_right_transport` proves, for any prime d and nonzero modulus M,

\[
0<x\le z\quad\Longrightarrow\quad
R_d(x)\le R_d(z)+\frac{\log z-\log x}{\varphi(M)}.
\tag{2.1}
\]

Its proof uses the same finite cutoff `A = ceil(z)` in the actual `primeError_eq_sum` identities for x and z. Every `lambdaClass` weight is nonnegative, so the positive-part ramp sum is monotone. The fixed logarithmic-derivative centering constant cancels. No analytic tail, signed selector, or RH/GRH supplier is a premise of this mathematical argument. The retained arithmetic provenance is Alpöge / Claude / Anthropic, lsernau/grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0; complete dependency qualification has not run. [Actual baseline source](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/New/Endgame/PrimeError.lean)

Because `log(z/x) ≤ (z-x)/x`, the transport gives

\[
R_d(x)\le R_d(z)+\frac{z-x}{3840x}.
\tag{2.2}
\]

The peer's pointwise mesh root uses (2.2) with `z-x ≤ D x^(1/2+s)` and a sample upper bound `R_d(z) ≤ C z^(-1/2+s)`. For `s≤1/2`, its conclusion is

\[
R_d(x)\le(C+D/3840)x^{-1/2+s}.
\tag{2.3}
\]

This is a **one-sided value transport**. It is not an absolute-norm bound, a global derivative norm, or a mechanism producing a favorable sample. In particular, no theorem of the form `|R_d'(x)| ≤ ...` is furnished by this delivery. The finite ramp formula has kinks at arithmetic sample locations, so an everywhere differentiable model must not be silently substituted. None of the direct energy reasoning below needs derivatives.

## 3. Direct pointwise-grid-to-S1 conversion

For `0<s≤1/2`, the authenticated peer grid has

\[
T=Y^{3/2},\quad h=Y^{1/2+s},\quad
K=\left\lceil\frac{T-Y}{h}\right\rceil,\quad
z_j=\min(Y+jh,T),\quad 0\le j\le K.
\]

Bounds at **every** grid point, with one constant C chosen before all horizons,

\[
R_d(z_j)\le C z_j^{-1/2+s},
\]

give the complete-window upper `(C+1/3840)x^(-1/2+s)`. The number of sample indices is less than `Y^(1-s)+2`. The last sample is clipped to the original right endpoint; no extension of the interval is permitted.

The actual S1 normalization is important. The source defines `weightedRamp d x = x * R_d(x)` and

\[
\operatorname{weightedEnergy}(d,Y)
=\int_Y^{Y^{3/2}}\frac{[xR_d(x)]_+^2}{x^2}\,dx
=\int_Y^{Y^{3/2}}[R_d(x)]_+^2\,dx,
\]

since the interval is positive. This is the energy in the frozen Good predicate. [PrimeErrorSource](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/OPICATerminal/Analytic/Weighted/PrimeErrorSource.lean), [positive-energy definition](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/OPICATerminal/Analytic/PositiveEnergyWindow.lean)

The existing exact receiver therefore gives

\[
E_d(Y)\le
\frac{(C+1/3840)^2}{2s}(Y^{3s}-Y^{2s})
\le \frac{(C+1/3840)^2}{2s}Y^{3s}.
\tag{3.1}
\]

This uses `energy_upper_of_pointwise_premise_complete_window`, preserving its subtracted lower endpoint. [Exact receiver](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Weighted/CompleteWindow.lean)

For the requested sequence, choose

\[
\kappa_i=\frac1{i+1},\qquad s_i=\frac{\kappa_i}{3}=\frac1{3(i+1)}.
\]

Then `0<s_i≤1/3`, and the energy amplitude in (3.1) is

\[
A_{i,d}=\frac{3(i+1)}2(C_{i,d}+1/3840)^2>0.
\]

It may depend on i and the selected d, but is fixed before the cofinal Y. This would give `Good κ_i d` if the required cofinal sample bounds were actually supplied. **The peer source supplies none of those sample bounds.** It only proves their interpolation consequence.

For the selected target, d must simultaneously satisfy `AllowedPrime d` and the actual `TwistsAvoid d b T`. The grid transport holds for every prime; it neither proves avoidance nor selects a prime with the sample estimate. Two unrelated existential witnesses cannot be joined. One prime for each i,b,T is sufficient, but that prime must be fixed before the first-scale horizon. No CountRich supplier is required if this direct selected-prime arithmetic estimate can be established.

## 4. A weaker concrete arithmetic estimate: positive-part grid squares

The pointwise grid asks for a maximum bound at every sample. For S1 energy this is stronger than necessary. The following is a **paper derivation from the authenticated actual transport (2.1)**; it is not delivered Lean source and is not a new claimed supplier.

Take any Y≥2, T=Y^(3/2), h>0, and the same clipped uniform grid

\[
K=\left\lceil\frac{T-Y}{h}\right\rceil,\qquad
z_j=\min(Y+jh,T),\qquad
\Delta_j=z_j-z_{j-1}\quad(1\le j\le K).
\]

Every cell is contained in the original closed window and has length at most h. Put

\[
Q_{d,h}(Y)=\sum_{j=1}^K\Delta_j\,[R_d(z_j)]_+^2.
\tag{4.1}
\]

For x in the j-th cell, (2.2) and positivity imply

\[
[R_d(x)]_+\le[R_d(z_j)]_++\frac h{3840x}.
\]

Squaring with `(a+b)^2≤2a^2+2b^2`, integrating each cell, and summing gives the source-specific quadrature inequality

\[
\boxed{
E_d(Y)\le 2Q_{d,h}(Y)+
\frac{2h^2}{3840^2}\left(\frac1Y-\frac1T\right)
\le2Q_{d,h}(Y)+\frac{2h^2}{3840^2Y}.
}
\tag{4.2}
\]

The actual finite-ramp formula supplies continuity on the positive compact interval, so all these finite interval integrals are legitimate. No derivative norm, two-sided error bound, residue cancellation assumption, or analytic tail is needed for this interpolation step. The constants are independent of d and Y.

Choose

\[
h=Y^{(1+\kappa)/2}.
\]

Then the interpolation error is at most `(2/3840²)Y^κ`. Consequently the following **concrete missing arithmetic inequality** is sufficient on a single already selected allowed, avoiding prime d:

\[
\boxed{Q_{d,Y^{(1+\kappa)/2}}(Y)\le C_dY^\kappa}
\tag{4.3}
\]

on cofinally many Y, with C_d≥0 fixed before those Y. It would yield

\[
E_d(Y)\le\left(2C_d+\frac1{7\,372\,800}\right)Y^\kappa,
\]

whose positive amplitude is fixed in the required order. The grid uses fewer than `Y^(1−κ/2)+2` sample indices. At κ_i it is therefore coarser than the peer's pointwise mesh, whose count is of order `Y^(1−κ_i/3)`.

| i | κ_i | Sufficient energy mesh h | Grid count order |
|---|---:|---|---|
| 0 | 1 | Y | Y^(1/2) |
| 1 | 1/2 | Y^(3/4) | Y^(3/4) |
| 2 | 1/3 | Y^(2/3) | Y^(5/6) |
| Increasing i | Tends to 0 | Exponent tends to 1/2 | Exponent tends to 1 |

In the exact arithmetic finite-sum coordinates, (4.3) asks to bound

\[
\sum_{j=1}^{K}\Delta_j
\left[
\sum_{m=1}^{\lfloor z_j\rfloor}
\lambda_{d,18480}(m)\left(\frac1m-\frac1{z_j}\right)
-\frac{\log z_j}{3840}
-\Re\operatorname{logDerivMean}(d,18480,1)
\right]_+^2
\le C_dY^\kappa.
\tag{4.4}
\]

The exact centering and cutoff are those in `primeError_centered_kernel`; no centering term is discarded. [Centered-kernel source](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/BoundaryPrimePopulation.lean)

Equation (4.4), jointly with the same d's actual finite-height avoidance, is a concrete arithmetic estimate sufficient for the target. The following prime-only version removes a quantitatively negligible higher-power term while retaining the centering constant.

### 4.1 Exact prime-only finite sums and the fixed centering

Fix an actual allowed prime d. Put M=18480 and write

\[
\lambda_d(n)=1_{n\equiv1\pmod M}\Lambda(n)(1-\chi_d(n)),\qquad
c_d=\Re\operatorname{logDerivMean}(d,M,1).
\]

Here `chiK` is the integer-valued quadratic character and is identified with the Legendre symbol by the retained source. Its multiplicativity gives `χ_d(p^k)=χ_d(p)^k`. Moreover `d≡9239 (mod M)` and `9239²≡1 (mod M)`, so exactly the even powers of the ramified prime d are in the residue class 1. [Actual weight and centering definitions](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/New/Endgame/PrimeError.lean), [quadratic character source](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Lib/General/NumberTheory/QuadField.lean)

For t≥1 define

\[
A_d(t)=\sum_{n\le t}\lambda_d(n),\qquad
\Theta_d(t)=
2\!\sum_{\substack{p\le t\ \mathrm{prime}\\p\equiv1\pmod M,\;\chi_d(p)=-1}}\log p,
\qquad H_d(t)=A_d(t)-\Theta_d(t).
\]

The factor two in Θ is exact: an unramified prime has quadratic character ±1, and the ramified prime d is not in the class 1. All unramified even higher powers vanish in `1−χ_d`; the remaining unramified higher powers are odd powers of inert primes. Therefore the exact finite higher-power sum is

\[
H_d(t)=
2\!\sum_{\substack{p\ \mathrm{prime},\ r\ge1\\
p^{2r+1}\le t,\;p^{2r+1}\equiv1\pmod M\\\chi_d(p)=-1}}
\log p
+\log d\left\lfloor\frac{\log t}{2\log d}\right\rfloor.
\tag{4.5}
\]

In particular H_d≥0. Each unramified prime contributing has p≤t^(1/3); for each such p, the number of odd exponents is at most `(log t/log p)/2`, so its total contribution is at most log t. There are at most t^(1/3) such primes. The ramified contribution is at most `(1/2)log t`. This proves, on paper and without a prime-counting theorem,

\[
0\le H_d(t)\le t^{1/3}\log t+\tfrac12\log t.
\]

Set

\[
q_d(x)=\int_x^\infty H_d(t)t^{-2}\,dt,\qquad
\eta_d=q_d(1),\qquad c_d^\theta=c_d-\eta_d.
\]

The integral converges and, for x≥1,

\[
0\le q_d(x)\le
\tfrac32x^{-2/3}(\log x+\tfrac32)
+\tfrac12x^{-1}(\log x+1)
\le2x^{-2/3}(\log x+\tfrac32).
\tag{4.6}
\]

Equivalently, η_d is the absolutely convergent sum of `λ_d(n)/n` over prime powers of exponent at least two. In the actual allowed residue class it is explicitly

\[
\eta_d=
2\!\sum_{\substack{p\ \mathrm{prime}\\\chi_d(p)=-1}}
\sum_{\substack{r\ge1\\p^{2r+1}\equiv1\pmod M}}
\frac{\log p}{p^{2r+1}}
+\frac{\log d}{d^2-1}.
\]

Thus `c_d^θ` is fixed once d is fixed, before every horizon or grid; it is not a sample-dependent centering. The displayed integral bound also gives `0≤η_d≤11/4`.

Define the centered prime-only expression

\[
P_d(x)=
2\!\sum_{\substack{p\le x\ \mathrm{prime}\\p\equiv1\pmod M,\;\chi_d(p)=-1}}
\log p\left(\frac1p-\frac1x\right)
-\frac{\log x}{3840}-c_d^\theta.
\]

Finite summation by parts gives

\[
\boxed{R_d(x)=P_d(x)-q_d(x)\le P_d(x)\quad(x\ge1).}
\tag{4.7}
\]

Indeed, the higher-power contribution to the finite kernel sum is `∫_1^x H_d(t)t^(−2)dt=η_d−q_d(x)`. Inserting this into the exact centered-kernel identity proves (4.7). Dropping higher powers while retaining the unadjusted constant c_d would not give (4.7); the fixed shift η_d is necessary. This derivation uses the retained finite-sum identity, not a conjectural tail or a zero-free region.

The independent analytic-interface calculation gives

\[
\int_Y^{Y^{3/2}}q_d(x)^2\,dx
\le12Y^{-1/3}\!\left[(\log Y+\tfrac32)^2
+6(\log Y+\tfrac32)+18\right]\longrightarrow0.
\]

That estimate confirms the higher-power term's size. For the upper-energy grid route, its nonnegativity in (4.7) is already enough; no additive energy allowance for q_d is needed. The parity, tail-integral, and centering statements in this subsection are paper derivations coordinated with `ANALYTIC_INTERFACE.md`; they are not newly compiled Lean roots.

### 4.2 The exact sufficient sampled inequality after removing higher powers

Use the same right endpoints z_j as above. For each x in the j-th cell, the authenticated transport and (4.7) give

\[
R_d(x)\le R_d(z_j)+\frac{\log(z_j/x)}{3840}
\le P_d(z_j)+\frac{h}{3840x}.
\]

Consequently (4.2) holds with the sample sum replaced by

\[
Q^\theta_{d,h}(Y)=
\sum_{j=1}^K\Delta_j
\left[
2\!\sum_{\substack{p\le z_j\ \mathrm{prime}\\
p\equiv1\pmod{18480},\;\chi_d(p)=-1}}
\log p\left(\frac1p-\frac1{z_j}\right)
-\frac{\log z_j}{3840}-c_d^\theta
\right]_+^2.
\tag{4.8}
\]

In particular the concrete missing arithmetic estimate is now

\[
\boxed{Q^\theta_{d,Y^{(1+\kappa_i)/2}}(Y)\le C_dY^{\kappa_i}.}
\tag{4.9}
\]

Every inner sum in (4.8) is finite. Its predicates, weights, kernel, and centering are specified by the actual source. The interpolation implication is

\[
E_d(Y)\le
2Q^\theta_{d,h}(Y)
+\frac{2h^2}{3840^2}\left(\frac1Y-\frac1{Y^{3/2}}\right)
\le\left(2C_d+\frac1{7\,372\,800}\right)Y^{\kappa_i}.
\tag{4.10}
\]

Thus C_d≥0 fixed before all Y gives the positive S1 amplitude `2C_d+1/7372800`, also fixed before all Y. This is a prime-only, source-specific estimate; it does not introduce another population predicate. Its proof remains the unresolved arithmetic task.

### 4.3 Exact sample count and quantifier order

For `κ_i=1/(i+1)`, Y≥2, and `h_i=Y^((i+2)/(2i+2))`, the number of right-endpoint samples in (4.8) is exactly

\[
K_i(Y)=\left\lceil
Y^{\frac{2i+1}{2i+2}}-Y^{\frac{i}{2i+2}}
\right\rceil,
\qquad
1\le K_i(Y)<Y^{\frac{2i+1}{2i+2}}.
\tag{4.11}
\]

The strict upper bound follows from `ceil a<a+1` and `Y^(i/(2i+2))≥1`. There are K_i+1 nodes if the initial endpoint Y is also listed, but only the K_i right endpoints require arithmetic samples. This is sharper than the general bound recorded above and covers every requested κ_i≤1, including `K_0(Y)=ceil(sqrt(Y)−1)`.

For each fixed i, b>1/2, and finite avoidance height τ≥0, the needed order is: choose one prime d with `AllowedPrime d` and the actual `TwistsAvoid d b τ`; choose one C_d≥0; then for every lower horizon B find Y≥max(B,2) satisfying (4.9) on that d's grid. The prime and constant may depend on i,b,τ, but never on B or the later chosen Y. Equations (4.8)–(4.10) then give the existing `Good κ_i d` condition. If such a construction were available for all i, monotonicity of Y^κ for Y≥2 would cover every κ>0 by choosing an i with κ_i≤κ. [Exact selected target and Good quantifiers](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Weighted/S1/Targets.lean)

The peer transport gives no cancellation in (4.8), and it selects no prime satisfying its bound together with avoidance. This inspection has not proved (4.3), (4.4), or (4.9), even at i=0. It has not supplied fixed-cutoff recurrence either.

## 5. Why the existing tail route misses every κ_i

For an actual fixed-prime absolute tail

\[
|R_d(x)|\le D_d x^{-q},\qquad q<1/2,
\]

the existing receiver gives the closed energy range

\[
\kappa\ge\frac32(1-2q)=3(1/2-q),
\qquad
A_d=\frac{D_d^2}{1-2q}.
\]

The amplitude cannot be dropped at equality. These are explicit conditional premises, not supplied arithmetic facts. [Fixed-power receiver and population consequences](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/BoundaryPrimePopulation.lean)

| Retained tail | Closed S1 threshold | Fixed amplitude | Gap above κ_0=1 |
|---|---:|---:|---:|
| q=1/8 | 9/8 | (4/3)D_d² | 1/8 |
| q=5/48 | 19/16 | (24/19)D_d² | 3/16 |

Every κ_i≤1 lies below both thresholds. At a grid point z, turning the q-tail envelope into the required pointwise grid envelope would require absorbing

\[
z^{1/2-q-\kappa_i/3}
\]

into one fixed constant. Its exponent is at least 1/24 for q=1/8 and at least 1/16 for q=5/48. Both factors grow without bound. At the endpoint z=Y^(3/2), even i=0 requires an unbounded amplitude factor Y^(1/16), respectively Y^(3/32). Thus this estimate cannot pay the desired fixed amplitude.

The energy-envelope failure is stronger: its ratio to Y^κ_i grows with exponent `9/8−κ_i` or `19/16−κ_i`. Finer interpolation cannot improve that arithmetic power. This proves a limitation of the supplied estimates; it does not assert a lower bound for the actual primeError from an upper envelope.

### A precise abstract countercontrol for that inference

For q=1/8 or 5/48 take the positive smooth comparison field r(x)=x^(−q). For x≥X_q:=(3840q)^(1/q) and z≥x,

\[
r(x)-r(z)=\int_x^z qt^{-q-1}\,dt
\le\frac1{3840}\int_x^z\frac{dt}{t}.
\]

It therefore obeys exactly the one-sided transport law at all sufficiently late scales, the corresponding absolute q-tail with constant one, and even `|r'(x)|≤1/(3840x)` there. Nevertheless

\[
\int_Y^{Y^{3/2}}r(x)^2\,dx
=\frac{Y^{\frac32(1-2q)}-Y^{1-2q}}{1-2q},
\]

which defeats every fixed amplitude at each κ_i. This comparison field is **not** the actual primeError and is not claimed to satisfy its arithmetic multiplicity structure. It rigorously shows why tail plus the delivered transport, or an added derivative bound of that scale, cannot establish the missing small-tolerance estimate without more arithmetic information.

For the new energy grid, the right-endpoint quadrature of this decreasing square differs from its integral by at most

\[
h\bigl(Y^{-2q}-T^{-2q}\bigr)\le hY^{-2q}.
\]

With h=Y^((1+κ_i)/2), that error has smaller exponent than the main energy term. The same countercontrol therefore defeats (4.3); using the coarser grid does not manufacture a favorable norm bound.

## 6. Tail, residual, and derivative assumptions must remain separate

| Interface | What is supplied or assumed | Relevance to direct S1 |
|---|---|---|
| Arithmetic right transport | Nonnegative actual lambdaClass ramp sum | Pays the interpolation term in (4.2) |
| Grid values or positive-part grid-square norm | No bound supplied by R3-05 | This is the missing first-scale arithmetic estimate |
| Derivative norm | No such theorem supplied; not assumed in the grid proof | Unnecessary for (4.2); a weak derivative bound cannot replace (4.3) |
| Balanced residual | Same-prime R_M,R_1, with coefficient chosen before all second-scale u | Stronger/different receiver interface; not needed to integrate direct grid bounds |
| EighthPowerTail | Explicit eventual **absolute** q=1/8 bound | Needed by the delivered pointwise-to-balanced adapter, not by direct S1 |
| FixedPowerTail(5/48) | Weaker conditional contour consequence | Not the EighthPowerTail premise; both miss all κ_i as first-scale estimates |
| Retained M51 selector | Used in balanced-to-pointwise direction | Does not furnish the first-scale grid norm |

In `balanced_of_pointwise_window_good`, the absolute tail is used only to control `-R_d(exp u)` uniformly for every `u≥10^6 log x`; the coefficient is set to A_x=0 before u. In the reverse direction, the actual M51 signed selector extracts a favorable second-scale u after the coefficient is fixed. These statements do not estimate the first-scale values in (4.4). [Actual balanced-selector source](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedPrimeBalancedSelector.lean), [second-scale tail source](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Analytic/GWIN/FixedPrimeTail.lean)

The conditional q=5/48 contour result can be adequate for certain second-scale selectors because of their large scale separation. It still cannot be relabelled q=1/8 or used to assert the missing first-scale power. [Actual power-margin selector](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Analytic/GWIN/FixedPrimePowerMargin.lean)

## 7. Exact open task and scope conclusion

For each fixed i,b,T, select one allowed prime d with the actual closed-rectangle avoidance, and prove the exact prime-only estimate (4.9), or the full finite-kernel estimate (4.4), on cofinally many complete windows with one finite C_d fixed before all requested lower horizons. The resulting energy amplitude would be `2C_d+1/7372800`, or the pointwise-grid route could use (3.1). The prime and its constant may depend on i,b,T; neither may change after the lower horizon is requested.

If the intended strategy instead averages over a finite prime pool, the pool and amplitudes must be fixed before arbitrarily late observations, and an actual estimate must show the favorable sample norm occurs on that same pool. R3-05 provides no such recurrence. Merely producing larger finite grids, new primes at later horizons, or numerical successes at finitely many windows does not fill this gap.

The new source-specific deductions in this follow-up are the explicit quadrature cost (4.2), the correctly centered prime-only samples (4.8), and the precise sample count (4.11). They identify a weaker concrete norm estimate sufficient for the selected S1 route. **No member of the requested positive null sequence has received an independent actual arithmetic supplier from the grid delivery.** All original OPEN dispositions and required dependency qualifications remain unchanged.

## 8. Finite exact source-algebra audits

`followup/drafts/selected_prime_power_controls.py` was run with Python 3.12.16 in ordinary and `-O` modes. Both exited 0 with the same 408229 explicit checks. The code contains no Python `assert` statements, uses no floating-point logarithms, and retains each sign identity as a rational coefficient vector in the formal basis `log(p)`.

The exhaustive comparison uses allowed primes 9239, 46199, and 64679, with primality checked by trial division. For each d it enumerates every higher prime power at cutoffs `1,1000,1000000,d²−1,d²,d²+1` and compares the literal λ coefficient with the odd-inert/even-ramified decomposition. The sieve is only 64680 bytes; the large numerical cutoffs do not cause boundary-sized allocations. In particular λ_9239(9239²) is exactly `log(9239)`, while the ramified contribution is absent immediately below that boundary.

There is a positive actual cubic term: p=21121 is prime, `p³=9422007154561≡1 (mod 18480)`, and its Legendre symbol at d=9239 is −1. Thus its λ coefficient is exactly `2log(21121)`. The program checks this term and the cubic support/multiplicity certificates exactly. The large-cube rational-identity check uses its explicitly enumerated parity carrier; it is not represented as a separate literal enumeration of every even prime power up to that large cutoff. The smaller complete enumerations are the independent naïve-versus-parity comparisons.

At 76 finite sample points, the rational coefficient identities verify

\[
L_K-\sum_{n\le x}\lambda_d(n)(1/n-1/x)
=\sum_{x<n\le K}\lambda_d(n)/n+H_d(x)/x\ge0
\]

for the stated higher-power carrier. Negative controls reject omission of `H_d(x)/x`, the opposite kernel sign, and the opposite centering shift when their coefficients are nonzero. Additional finite certificates check `p^(weighted multiplicity)≤K`, `p³≤K`, and `d^(2·ramified count)≤K`. These controls audit the source algebra and finite boundaries; they prove no infinite estimate, avoidance, Good condition, cofinality, or Lean theorem.

| Artifact | SHA-256 |
|---|---|
| `followup/drafts/selected_prime_power_controls.py` | `bdf73dbe19f488b3fe3c757f973ae7db8f78fff5eb9a9fb558ac88b950dcc1de` |
| `followup/qualification/selected_prime_power_controls.normal.log` | `9e023a6d57b5b304a9b9b531163041d371798d6658ba91dd18371873bffc0fa8` |
| `followup/qualification/selected_prime_power_controls.optimized.log` | `e6d32b5b0566fadcefcbc00bad729895171b491d2afc549cb9ae4f87df9c87f1` |
| `followup/qualification/selected_prime_power_controls_manifest.json` | `bc27cc0466b13e9e02c9c5c2fcc7255fe9dd4cabeba1615c62aa26e6f94c096a` |
