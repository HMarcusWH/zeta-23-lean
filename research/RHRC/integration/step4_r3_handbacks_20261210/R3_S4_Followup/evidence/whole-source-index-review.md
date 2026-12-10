# Independent source review: WholeSourceIndex and its frozen expectations

10 December 2026. Reviewer: R3 S4 / physical source.

**Disposition: source-level mathematical review only. No compiler, expected-type consumer, dependency export, alternate kernel, or qualification pass was run.** No candidate source was edited by this reviewer.

The reviewed whole-source pipeline has no identified mathematical or quantifier error. Its two public statements agree with the corresponding frozen literal predicates. The price assembly is consistent with the actual served, unmarked, level, and outside-support branches. One possible tactic robustness issue was sent to the author and corrected; the corrected lines were read back. It was not an observed compiler error.

## 1. Reviewed bytes and fixture boundary

Paths below are relative to `/workspace/scratch/f681b5158220/repo`.

| File | SHA-256 at review |
|---|---|
| `Zeta23Arithmetic/Research/Step4Compression/S4/WholeSourceIndex.lean` | `370a2da60824f220efcb00ca3c201d770ade98944406209ccbd016bb6145296f` |
| `Zeta23Arithmetic/Research/Step4Compression/S4/MarkedSourceCost.lean` | `e1f66372ee40438430026f9aafbb6f938b751c9a532e3d162bdbc5d8c48a2675` |
| `verification/step4-pr333/r3-s4-followup-20261210/WholeSourceIndexExpected.lean` | `684d3999670a13855d5c9b69010fcf0d5b7c130203ab9ae0cf94551abda5f9a8` |
| `verification/step4-pr333/r3-s4-followup-20261210/MarkedSourceCostExpected.lean` | `210907319c16f793e3afcb647770c63108ec707d4b7295b313209be503508ce7` |
| `verification/step4-pr333/r3-s4-followup-20261210/SourcePriceExpected.lean` | `f858aa72b5f92ddf757980bbfb27de5d7d13cf237c4ca4935c1e9b8652e140e9` |

The first fixture freeze is commit `5bdf13d6e00af3718f0606117cad90ab8db8758b`; the level-price and affordability freeze is `8c8debd9b1ab913b72bce6d4dea2c6fb11318b5d`. These precede the candidate bodies. None of the three expected-type files imports either new candidate.

`MarkedSourceCost.lean` was absent at the start of this review and present at the final read. It contains both `m48_level_price_le` and `m48_cost_ratio_affordable`, so the initial concern about a missing source-price import is resolved. No extra import is needed for the current placement of those declarations.

The hashes above identify the final candidate bytes covered by this review. The initial whole-source hash was `218a0beef144a29632f716dc5216d40dad5ca75d0163711f791de67615947f0e`; the author then replaced the two `hpoint` tactic fragments discussed in §8, and those corrected fragments were read back on 10 December 2026. Later source changes require their own readback; this note does not automatically cover them.

## 2. Literal statement comparison

The two `WholeSourceIndex.lean` public roots preserve all components of the frozen predicates:

- `m48_whole_source_index` uses the full local integral ramified source, pulled back by the actual ramified subtype. It uses the actual scaled identity translate, the retained local valuation of the same rational `q`, and the intersection of the actual integral physical targets over every coprime multifold twist. Its natural index exponent remains existential after the place and full mark; its real cap contains neither.
- `m48_whole_source_family_index` assumes one rational `q` with the hybrid valuations for every rational prime. It covers every finite translate set and every original eligible finite family from `D.integralRamified`, and concludes the original `D.IndexLe` predicate at the exact smaller coefficient in the fixture.

The four new public numerical/type roots in `MarkedSourceCost.lean` also retain the frozen statements: literal raw replicated-list cost, actual product `HasType`, level price, and affordability ratio. No complex dimension was silently replaced by physical rank or ramified dimension. The candidate still uses `finrank ℂ D.Column` throughout.

This is a manual statement comparison, not elaboration of a literal expected-type consumer.

## 3. Whole source to all-twist target

Write `O = embValRing`,

\[
M=A\mathbin{\mathrm{comap}}\mathrm{ramifiedSubtype},\qquad
N=\bigcap_{\vartheta:\,p\perp\mathrm{levelNorm}(\vartheta)}
  \Theta_\vartheta^{-1}(\mathrm{integralForms}_\iota).
\]

The sharpened source type supplies a natural exponent `r` and an `IndexDvd` statement for the full column lattice and the literal marked target

\[
YA+p^{j_p}A.
\]

`IndexDvd.comap` is applied along the actual ramified inclusion. Every transformed source vector in that marked target has integral physical image for every allowed twist by `m48_marked_physical_integral`. Therefore the target after pullback really is the full intersection `N.comap f_1`; no desired source index is inserted as an assumption.

The stronger intersection target is justified by a single source matrix whose source membership condition is independent of the twist. It is not inferred by interchanging unrelated `∀ϑ ∃Uϑ` quantifiers.

Using the local source `M` is safe for the original contract: a globally integral ramified column belongs to it by specializing its defining universal integrality condition at this prime and place. The proof does not claim that the global intersection generates the entire local source.

## 4. Identity translate to every caller family

The private family lemma proves

\[
N\mathbin{\mathrm{comap}}f_s=N\mathbin{\mathrm{comap}}f_1
\]

by applying the actual physical-preimage equality separately under each twist quantifier. This equality rests on the integral actual row action in `UniversalSourceDepth.lean`; invertibility of a complex representation alone would not have justified it.

The same source exponent `r` is consequently used for every translate. `IndexDvd.sup` then gives determinant divisor

\[
p^{r|t|}
\]

on the joint span of the actual translate images and `N`. Every original caller row belongs to this span by its actual `Set.image2` witness. The proof retains the translate factor; it does not assert equality of the image lattices or discard cross-translate cancellation.

There is no linear-independence, nonzero-row, distinct-row, or nonempty-family assumption. `IndexDvd` itself quantifies over arbitrary finite families. The empty family has the ordinary empty determinant, and an empty translate set with a nonempty family is excluded by the existing eligibility hypothesis rather than by a new premise.

The local matrix in `m48_marked_source_family_matrix` is chosen before all coprime twists. The later private price lemma specializes that stronger statement to one twist. The global `IndexLe` conclusion only requires the weaker order `∀place,twist ∃matrix`, so no quantifier loss occurs.

## 5. Determinant norm and global charge

Let `L = D.logB` and

\[
\alpha=\frac{128}{3L}+\frac{1}{3L^2}.
\]

For a prime in the exceptional nonsplit branch, the failure of unmarked-scale eligibility implies that the prime is served. `IsServed` includes `¬IsShortPrime`, so the literal source definitions yield

\[
\mathrm{allowedLoss}(p)=3faL^2/p,
\qquad
\alpha\,\mathrm{allowedLoss}(p)=(128L+1)fa/p.
\]

This is the equality used in the code. It does not treat every served prime as exceptional: a served prime that is unmarked-scale eligible is handled earlier at zero index cost.

The determinant-norm conversion has the correct orientation. From `det U ∣ p^(r|t|)` in the valuation ring,

\[
\|\iota(\det U)\|\ge p^{-r|t|}.
\]

The bound `r ≤ ((128L+1)fa/p) dim Column` then gives the displayed exponential lower bound. This uses the valuation-ring divisibility relation and the normalization `norm_p_eq_inv`; it makes no DVR or uniformizer assumption.

The fixed charge function is

\[
w(p)=
\begin{cases}
0,&p\text{ is unmarked-scale eligible},\\
\alpha\,\mathrm{allowedLoss}(p)\log p,&p\in\mathrm{nonsplitPrimes}\text{ otherwise},\\
\mathrm{allowedLoss}(p)\log p,&\text{otherwise}.
\end{cases}
\]

It is defined before any place or twist is chosen. It depends only on the arithmetic datum and the prime. Multiplication by `|t| dim Column` also precedes places and twists. The natural determinant exponent and the mark may vary locally; the charge does not.

For every finite set `U` of natural numbers, the code uses the valid pointwise bound

\[
w(p)\le\alpha\,\mathrm{allowedLoss}(p)\log p
 +\mathbf 1_{p=N}\,\mathrm{allowedLoss}(N)\log N.
\]

Together with the retained allowed-loss sum and the new level bound, this gives

\[
\sum_{p\in U}w(p)
\le\left(\alpha+\frac{480}{L^2}\right)\mathrm{budget}
=\left(\frac{128}{3L}+\frac{1441}{3L^2}\right)\mathrm{budget}.
\]

The coefficient `1441` is therefore correct: `1 + 3·480 = 1441`. The pointwise estimate intentionally overcounts part of the level charge; this weakens the bound but does not invalidate it.

The local cases match this charge:

1. Unmarked-scale eligibility: identity determinant and integral images.
2. Exceptional nonsplit prime: the new source estimate at the retained valuation, which equals the hybrid valuation precisely in this branch.
3. Level prime `N`: the retained actual Fourier/level index at the unchanged hybrid scale.
4. Outside both supports: the rational scale is a unit; the actual ordinary integral-image lemma gives identity determinant. The excluded quadratic ramified prime belongs to the nonsplit support, as required.

No smaller determinant charge is substituted into the rational scale exponent. The same `q` is used in all four cases.

## 6. Numerical/type source cross-check

The raw marked-cost improvement is substantive arithmetic about the actual source list. Its proof bounds the jet, rounding, and constant terms separately, retaining the natural ceiling. The three normalized tail terms are each bounded by `1/4` using actual scale inequalities, and their sum is safely bounded by one.

The mark-exponent sum counts disjoint fibers of the actual map from tops to induced places. Its bound `a f` is valid for any finite marked-place set; no surjectivity or partition assumption stronger than the source definitions is used. Combining it with `|Λ| ≤ f` gives the coefficient `(128L+1)fa/p`.

The actual product and its multiplicities are unchanged. `HasType.prod` supplies the natural index exponent from the individual marked-operator statements; the new raw bound changes only its real upper bound.

The level estimate follows from the actual inequalities

\[
\log N\le30mL,\qquad m^2\le4x,\qquad xb\le a,
\]

which give `4mfb log N ≤ 480 faL = (480/L²) budget`. Affordability at `L ≥ 64` has ample margin. These checks are algebraic/source review, not confirmation that Lean's inference and tactics close the goals.

## 7. Direct proof dependencies and qualification limit

No direct proof call to any of the following was found in the two new files:

- `IsMarked.hasType_prod_markOperator_pow` (the old final marked-product cap).
- `exists_indexDvd_Bmu_divisible` (the old final column-index supplier).
- `hybrid_short_index` or `short_forms`.
- A final `exists_m48_*` normalization supplier.

The source does use the individual marked-operator `HasType`, marked gauge/physical transfer, actual translation integrality, allowed-loss summation, ordinary integral images, and the level Fourier-index result. Those are retained arithmetic dependencies. The import closure contains other declarations; a manual absence of direct calls is not a transitive proof-term exclusion receipt or independent B051/B052 qualification.

The new global theorem supplies a smaller sufficient index certificate for the exact caller family. It does not compute the minimum determinant depth, measure the physical extra kernel, or prove that expensive layers are removed by that kernel. It also does not by itself construct the ordinary norm witness; that must be paired with the same-scale source witness in the normalization assembly.

## 8. Applied source robustness fix

In two `hpoint` branches the initial code proved nonnegativity of

```lean
if l = D.N then D.allowedLoss D.N * log D.N else 0
```

with `by split_ifs <;> positivity`. The needed fact is already available as `hprice D.N`. Because `allowedLoss` is not a bare nonnegative variable and `hprice` is locally quantified, explicit use is more robust:

```lean
by
  split_ifs
  · exact hprice D.N
  · exact le_rfl
```

This suggestion was messaged to the author, who applied it in both branches. The final source hash in §1 includes the correction, and the changed fragments were read back. No compiler failure was observed; this was a robustness improvement rather than repair of a demonstrated error. The theorem and mathematical proof are unchanged.

## 9. Resonant control for the separate saturation paper

The requested control is valid over `A = ℤ²`, and equally over the local coefficient ring at 2. Let

\[
T(x,y)=(y,x),\quad R=I-T,\quad Y=I+T,\quad p=2,\quad a=1.
\]

Then

\[
R(A)=A_R=\mathbb Z(1,-1),
\]

so ramification is exactly saturated. Nevertheless,

\[
K=(YA+2A)\cap A_R=A_R,
\qquad
J=Y(A_R)+2A_R=2A_R.
\]

Indeed `YA` is the diagonal line, and `YA + 2A` consists of pairs whose coordinates have equal parity. Every `(z,-z)` has that property. On the other hand, `Y` vanishes on `A_R`. Thus `(1,-1) ∈ K \setminus J`.

There can be no integral retraction `E : A → A_R` commuting with `Y`: writing `E(e_1)=u(1,-1)` and `E(e_2)=v(1,-1)`, retraction gives `u-v=1`, while commutation gives `u+v=0`. These imply `2u=1`.

The separate paper note does not make the invalid inference exposed by this control. Its §5 explicitly distinguishes exact saturation and the image identity `R(YA+p^aA)=YA_R+p^aA_R` from the potentially strict ramified intersection. Its proposed smaller `dim Ramified` type argument instead reconstructs the actual Hecke coordinate formula on the augmentation module and is labelled unformalized. The control is an inference diagnostic, not a counterexample to the actual arithmetic `Data` or to the new whole-source candidate.

