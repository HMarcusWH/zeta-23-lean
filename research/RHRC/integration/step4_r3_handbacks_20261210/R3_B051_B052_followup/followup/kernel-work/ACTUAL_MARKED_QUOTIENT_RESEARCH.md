# R3-02 follow-up: actual marked quotient and the retained determinant charge

## Result and scope

The actual full marked source already has a determinant bound that fits the original selected-family cap. The useful transfer is at the complete marked truncation `jetCeil p`, with the sharpened retained `hasType_prod_markOperator_pow` bound. Its exponent is at most

\[
3\operatorname{loss}(p)\,\dim_{\mathbb C}\mathrm{Column}
=\operatorname{allowedLoss}(p)\,\dim_{\mathbb C}\mathrm{Column}
\]

at a nonsplit prime. The existing all-place sum theorem **already includes this factor 3**. After ramified pullback and the actual physical marked-integrality bridge, finite sums of translated images have determinant charge at most

\[
|t|\,\dim_{\mathbb C}\mathrm{Column}\,
\operatorname{allowedLoss}(p)\log p.
\]

This is a retained B051/B052 arithmetic route. It bypasses the closing theorem `Data.exists_indexDvd_Bmu_divisible` in the proposed new proof bodies, but is not an independent replacement for the retained twisted-Hecke input. No claim is made about an optimal determinant, an actual Smith profile, or new qualification of the retained source. The earlier uniform row-clearance construction is not needed for this bound.

This note audits source at `44964256cab43caaa705f900a0ddccfbbb4cb162`. The independent literal fixture was written before candidate authorship at `followup/kernel-work/MarkedQuotientIndexExpected.lean`, SHA-256 `efcb7a9ea67477a2390063b1d708e2a8bf70e0ef36e2fb4efc063afc305bb3df`; the parent froze it in commit `2e26ddff801870ba36966f375a496456e6d1a59f`. The candidate module is `Continuation/M48MarkedQuotientIndex.lean`, with roots `Data.m48_marked_physical_quotient_index` and `Data.m48_marked_physical_family_matrix`. A whitespace-normalized source-signature comparison against both literal fixture types passed. No Lean compilation or kernel/dependency qualification was performed by this agent. The parent owns qualification and packaging. No peer source has been imported as a qualified theorem.

## Exact local modules and the actual physical kernel

Fix a rational `q`, a nonsplit prime `p`, an embedding place `ι`, and a full mark `Λ` at that place. Let `O = embValRing`. This is the actual valuation ring used by the source; no discrete valuation or uniformizer assumption is introduced. Put

\[
\begin{aligned}
A&=\texttt{Data.integralColumns},\\
Y&=\left(\prod_{l\in\Lambda}\texttt{markOperator}(l)\right)^m,\\
j&=\texttt{jetCeil}(p),\qquad S_j=Y(A)+p^jA,\\
u&:\mathrm{ramifiedColumns}\longrightarrow\mathrm{Column},\\
M&=u^{-1}(A),\qquad K_j=u^{-1}(S_j),\\
f_s&=((q:\mathbb C)\,\texttt{projectedPoincare}(s))|_O,\\
N_{\mathrm{all}}&=\bigcap_{\vartheta:\,p\perp\mathrm{levelNorm}(\vartheta)}
\Theta_\vartheta^{-1}(\texttt{integralForms}(\iota)).
\end{aligned}
\]

The valuation of q is the retained scale at this p. The target is a single submodule intersecting **all permitted multifold twists**. Its coefficients may depend on ι, but its eventual logarithmic majorant does not.

The concrete denominator preimage is `C_s = f_s⁻¹(N_all)`. The R2 physical theorem proves `K_j ⊆ C_s`; of course `ker f_s ⊆ C_s` as well. Thus the actual kernel saturation `K_j + ker f_s` and any additional physical integrality both enlarge the target. For a finite translate family the actual sum map is

\[
F_t((\phi_s)_{s\in t})=\sum_{s\in t}f_s(\phi_s).
\]

Its joint kernel includes cross-translate cancellation. The proposed determinant proof never replaces this kernel by a product of the individual kernels. It gives an upper bound on the actual image quotient using repeated `IndexDvd.sup`, so any extra cancellation can only improve an already affordable certificate.

No numerical estimate of the extra kernel is necessary for this retained cut. A future independent route that forbids B051/B052 would still need an independent arithmetic estimate of this preimage or joint quotient; neither complex rank nor translate covariance supplies that estimate.

## The retained operator is enough to control the quotient

The exact retained root is `Data.IsMarked.hasType_prod_markOperator_pow` in `New/Columns/LocalStatement.lean`. It states

\[
Y(A)\subseteq A,\qquad
\exists\ell\in\mathbb N:\quad
\ell\le3\operatorname{loss}(p)\dim_{\mathbb C}\mathrm{Column},
\quad \operatorname{IndexDvd}(A,S_j,p^\ell).
\]

This is obtained from the actual marked Hecke operator type theorem, its repeated product, the full arithmetic size inequalities, the marked-fiber count, and the exact truncation j. It is sharper for the present purpose than retaining the uncontracted raw affine-in-truncation cost in the previous intermediate-depth module.

The definition of `IndexDvd` is a finite coefficient-matrix statement: every finite family in the first module admits a square O-matrix whose determinant divides the specified scalar and whose recombinations lie in the second module. It needs no quotient-freeness or invariant-factor decomposition. `IndexDvd.comap` pulls this statement through the literal inclusion u. Because `m48_marked_physical_integral` sends every element of K_j to N_all under every f_s, it gives

\[
\boxed{\operatorname{IndexDvd}(M,C_s,p^\ell)\quad\text{for every }s,}
\]

with the **same** ℓ. The exponent is chosen after p, ι, Λ but before s, t, the caller family and the multifold twist. Its displayed upper bound depends only on D and p.

For

\[
Q_t=\operatorname{span}_O\bigl(N_{\mathrm{all}}
\cup\{f_s(\phi):s\in t,\ \phi\in M\}\bigr)
\]

the retained generic sum rule yields

\[
\boxed{\operatorname{IndexDvd}(Q_t,N_{\mathrm{all}},p^{\ell|t|}).}
\]

An arbitrary eligible family of rows from the all-place integral ramified source lies in Q_t. Evaluating this index assertion gives a matrix B with `det B ∣ p^(ℓ|t|)`, and its recombinations are theta-integral for **all permitted twists simultaneously** at ι. In particular, the matrix can be chosen before the twist. Empty translate sets, empty families, repeated rows and dependent rows stay in the literal type.

No assumption that Y preserves the ramified range is needed. No decomposition of `S_j ∩ ramifiedColumns` into separate intersections is used. The required operation is the comap of the full sum S_j. This removes the previously noted lack of an integral ramified retraction from this endpoint argument.

## Why the physical marked-integrality input is the actual one

`New/Columns/JetExponentBound.lean` defines each marked operator as `p^(markExponent l)` times the restricted actual local split Hecke operator. `New/Columns/MarkedPrimeType.lean` supplies its type through `Columns.hasType_markOperator`; the latter uses the true coordinate-intertwining premise hY from `New/Columns/TwistedHeckeType.lean`. This hY identifies the coordinate twisted-Hecke endomorphism with the column markOperator. It does not assert a physical-row intertwining.

The separate physical connection is exactly `Data.m48_marked_physical_integral` in `Continuation/M48PhysicalIndexTransfer.lean`. For a ramified φ in S_j it decomposes φ as `Y(u)+p^j v`, uses the retained marked Bμ gauge for the first term and the jet-clearing Bμ gauge for the second, adds the resulting integral lifts, and then invokes the actual seesaw and good-projector integrality. The decomposition terms u,v are integral columns; they need not be ramified separately. The seesaw is applied to their ramified sum φ.

The scale conversion is exact. The proof uses

\[
\beta=\lceil\operatorname{gain}(p)-3\operatorname{loss}(p)\rceil,
\qquad
\operatorname{retainedScaleExponent}(p)
=\lfloor3\operatorname{loss}(p)-\operatorname{gain}(p)\rfloor=-\beta.
\]

The marked gauge exponent is `2 loss − gain`; the jet summand has gauge exponent `loss − gain`. Their comparison with `−β` uses the actual `1 ≤ loss(p)` bound. Thus there is no missing unit of valuation or sign reversal in the endpoint transfer.

The B052 elementary-divisor cost must retain both end factors `w^S`: together they contribute `w^(2S)=p^S`. The proposed route calls the complete retained type theorem, preserving these factors and its resulting constant 3. It does not replace that theorem with a one-ended factorization or charge only one `w^S`.

## Charge before places and twists

For fixed t, define a prime charge independently of the local place and twist by

\[
e_t(p)=|t|\dim_{\mathbb C}\mathrm{Column}\,
\operatorname{allowedLoss}(p)\log p
\]

on the exceptional set, and zero on the established zero-cost branches. The natural witness ℓ and the actual matrix may vary with ι and the selected full mark. Since ℓ is bounded by the same `allowedLoss(p)·dimColumn`, determinant divisibility in the actual valuation ring gives

\[
\|\iota_p(\det B)\|\ge p^{-\ell|t|}
\ge\exp(-e_t(p)).
\]

The second inequality uses p prime, hence `log p ≥ 0`, and the bound on ℓ. It does not choose a uniform integer exponent after all places; the uniform real price is enough for the literal `IndexLe` quantifier order.

The exact retained definition in `New/Columns/SizeEstimates.lean` is

\[
\operatorname{allowedLoss}(p)=
\begin{cases}
3\operatorname{loss}(p),&p\in\mathrm{nonsplitPrimes},\\
4mfb,&p=N,\\
0,&\text{otherwise}.
\end{cases}
\]

The level is not nonsplit. The theorem `Data.sum_allowedLoss_mul_log_le U` gives, for every finite U,

\[
\sum_{p\in U}\operatorname{allowedLoss}(p)\log p\le\mathrm{budget}.
\]

Consequently

\[
\sum_{p\in U}e_t(p)\le|t|\dim_{\mathbb C}\mathrm{Column}\,\mathrm{budget}.
\]

For an original selected prefix w, its literal `count` field supplies

\[
|w.t|\dim_{\mathbb C}\mathrm{Column}
\le5\,\mathrm{rowDim}\log(1+b^2),
\]

so the final selected charge lies within exactly

\[
5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget}.
\]

No division by rowDim, positivity of rowDim, rowwise depth bound, rank-to-index implication or new selection theorem is involved in this arithmetic inequality. The ordinary norm and covolume bounds stay attached to the same q,t,y through the existing selected-prefix receiver.

For the hybrid rational scale, every exceptional nonsplit prime has `¬isUnmarkedScalePrime`, so its hybrid exponent equals its retained exponent. Such a prime is served: otherwise `isUnmarkedScalePrime_of_not_served` contradicts exceptionality. `exists_isMarked` therefore gives a full mark at every local place. The proven unmarked branch costs zero. The level Fourier branch costs `|t| dimColumn·4mfb·log N` once; `m48_level_projected_index` derives that branch directly from the Fourier operator index and gauge, using the generic private column receiver rather than the closing marked-index theorem.

At a served prime, the actual definition of `IsServed` includes `¬IsShortPrime p`. Hence `loss(p)=fa(logB)^2/p`. Writing `L=logB` and using the actual `budget=faL^3`, the precise local logarithmic charge per unit `|t| dimColumn` is

\[
\operatorname{allowedLoss}(p)\log p
=\frac{3\log p}{pL}\,\mathrm{budget}.
\]

For `p=535919` and `L≥64`, this ratio is less than `1.154×10⁻⁶`. The floating diagnostic is approximately `1.153836182791×10⁻⁶` at L=64. An exact rational check in `served_charge_diagnostic.py` verifies `Σ_{k=0}^{40}(1649/125)^k/k! > 535919`, hence `log(535919)<1649/125`, and verifies `3(1649/125)/(64·535919)<577/500000000=1.154×10⁻⁶`. This is a paper arithmetic certificate with a reproducible rational check, not a Lean theorem or a computed physical profile.

Thus the served fixture `d=9239`, `p=535919` supports an affordable retained determinant diagnostic. The determinant is bounded by the source HasType exponent. No claim about the minimum depth of any actual row is inferred from this number, and no global charge is obtained by summing only this one prime.

## Actual-kernel investigations and limits

The companion R3-04 handback describes actual covariance `f_s = ρ(s) f_1` and integral invariance of N under ρ(s), hence equality of single-translate physical denominator preimages. Its candidate status is retained here; this note neither imports it nor treats it as qualified. Even if qualified, equality of these preimages alone does not remove the finite-translate factor, because different translated images can add independent quotient directions. The present certificate safely retains |t|, which already fits the literal count bound.

The ramifying operator in `New/Columns/ChainValuation.lean` is a product of `1−centralRep(centralGen w)`; the source defines ramifiedColumns as its range. It is not supplied as an idempotent or as an integral retraction. Centrality suggests commutation with the Hecke operators, but no p-unit averaging denominator is available uniformly from the present definitions. The level condition `N ≡ 1 mod cycloConductor` does not state `p ∤ N−1`. This investigation does not assert a ramified integral direct-sum splitting. The endpoint pullback does not need one.

The good projection is the actual central idempotent e₀, scaled by |G|. `goodProjTranslate_mem_integralForms` uses integrality of its scaled coefficients. It supplies no quantitative p-content or occupancy estimate for the discarded isotypic directions. `reflectionSum_mul_e₀` gives explicit annihilated reflection-sum relations, but no inspected source correlates those relations with all expensive marked elementary-divisor directions at a served p. This note claims no new kernel-depth saving from them.

## Exact dependency and qualification boundary

The proposed local proof uses these mathematical inputs:

1. `Data.IsMarked.hasType_prod_markOperator_pow` — actual retained B051/B052 product type, including its numerical contraction to `3 loss(p) dimColumn`.
2. `Data.m48_marked_physical_integral` — actual marked-source, seesaw and physical-integrality bridge.
3. `IndexDvd.comap` and `IndexDvd.sup` — generic finite determinant transport.
4. `Data.allowedLoss` at nonsplit p — conversion to the already budgeted price.

The global selected assembly additionally uses the existing exceptional-set receiver, zero-cost unmarked/unit branches, direct level Fourier branch, `sum_allowedLoss_mul_log_le`, and the selected-prefix count and ordinary covolume record. The intended new bodies do not call `exists_indexDvd_Bmu_divisible`, `hybrid_short_index`, `exists_m48_hybrid_normalization`, `Data.short_forms`, or any terminal. Imports alone do not certify a value-dependency cut; complete compiler dependency qualification remains a separate obligation.

The advance is an explicit, source-faithful lower-level determinant certificate and its exact all-place charge. The retained arithmetic already contains its ingredients. It does not upgrade the original independent supplier status, establish the R3-03 optimal row-depth profile, or admit any unqualified peer root.

Retained arithmetic attribution: Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.
