# Independent source review: selected marked-endpoint supplier

## Verdict and scope

**No mathematical arithmetic error, quantifier-order mismatch, selected-family change, or original-cap weakening was found in the reviewed source.** The assembled argument supplies a source-level derivation of the literal selected-index supplier and `ExactShort`, relative to the stated retained arithmetic and uncompiled peer inputs. This is a paper/source review, not a Lean elaboration, rigid type comparison, dependency-closure audit, fresh-kernel check, or scientific admission.

Reviewed candidates:

- `followup/SelectedEndpointSupply.lean`;
- `followup/quotient/MarkedEndpointPrice.lean`;
- `followup/rank/OriginalTargetPrefix.lean`.

I also read the frozen global expectation, the R3-02 `M48MarkedIntermediate` body, the retained physical transfer, the exceptional-place receiver, the original predicates and cap, and the arithmetic definitions supporting the new estimate. Exact file hashes and read paths are in `SelectedEndpointSupply_review.json`.

This reviewer authored `OriginalTargetPrefix.lean` earlier. The audit is independent of the authorship of the new endpoint arithmetic and assembled global supplier; it is not represented as an independent authorship review of that prefix helper. No candidates were edited during this review. No Lean, tests, CI, or cloud queries were executed.

## 1. The raw marked cost has the stated coefficient

Write `L=D.logB`, `A=D.a`, `f=D.f`, `m=D.m`, `c=dim_C Column`, `j=jetCeil p`, and `k=|Λ|`. The actual repeated-list cost in `MarkedEndpointPrice.lean` expands to

\[
\overline C_\Lambda(j)
=c\left[\frac{128L}{p}\sum_{\lambda\in\Lambda}A_\lambda
+mk\left(\frac{j}{x^{14}}+x^{40}\right)\right].
\]

The factor `m` cancels only in the first term, where the original single-mark price contains `1/m`. It remains on both error terms. This is the correct expansion of the literal source list, rather than a replacement cost model.

The source definition `markExponent λ = A * #{τ∈tops | inducedPlace τ=λ}` gives

\[
\sum_{\lambda\in\Lambda}A_\lambda
=A\,\#\{\tau\in\mathrm{tops}:\mathrm{inducedPlace}(\tau)\in\Lambda\}
\le Af.
\]

No fiber is counted twice. The marked-set cardinality bound gives `k≤f`, and the actual ceiling gives `j≤2mfA/p+1`. Substitution yields

\[
\frac{\overline C_\Lambda(j)}c
\le\frac{Af}{p}
\left(128L+\frac{2m^2f}{x^{14}}
+\frac{mp}{Ax^{14}}+\frac{mpx^{40}}A\right).
\]

The source-scale inequalities used are

\[
m^2f\le x^{14},\quad mpx^{40}\le A,\quad x\ge1,\quad L\ge4.
\]

They imply the three error terms are at most `2`, `1`, and `1`, respectively, so the bracket is at most `128L+4≤129L`. The explicit positive denominators are supplied in the proof. Finally, the retained `Data.le_loss p` is

\[
\frac{fAL^2}{p}\le\mathrm{loss}(p),
\]

giving exactly

\[
\boxed{\overline C_\Lambda(j)\le\frac{129}{L}\mathrm{loss}(p)c.}
\]

The required small-prime condition is present in `IsMarked.nonsplit`; it supplies the local `HasLogUpper p logX₁` used by the magnitude calculus. From the actual scale data, `m` has logarithmic size at most `logX/2+2`, `f` at most `11logX+(log L)/5+P.c`, and `A` at least `exp(L+logX)`. Thus the proposed inequalities have the expected large margin; they do not reverse the scale order. Their automation remains uncompiled.

The marked set and its fiber counts may depend on the p-adic place. The final right-hand side does not. This is the part that makes the new arithmetic usable by the global index predicate.

## 2. Endpoint transport produces the correct local determinant price

`m48_marked_intermediate_family_matrix` is instantiated at `a=jetCeil p`. Its residual factor is

\[
p^{j-a}=p^0=1.
\]

The resulting local matrix satisfies

\[
\det B\mid p^{\ell|t|},\qquad
\ell\le (129/L)\mathrm{loss}(p)c.
\]

Because the coefficient matrix is over the actual embedding valuation ring, divisibility gives the correct inequality direction:

\[
p^{-\ell|t|}\le\|\iota_p(\det B)\|.
\]

Multiplying the exponent bound by nonnegative `|t| log p` and applying the increasing exponential gives

\[
\exp\left[-\frac{129}{L}\mathrm{loss}(p)c|t|\log p\right]
\le\|\iota_p(\det B)\|.
\]

The `log p` factor is retained. The proof does not identify `det B` with a prime power, treat `p` as a discrete uniformizer of the coefficient ring, or charge every row at a worst-case clearing depth. It uses precisely the determinant-divisor statement of the source theorem.

The intermediate theorem forms the target as the intersection over all permitted multifold twists before calling `IndexDvd.sup`. Hence its matrix is chosen before those twists. The endpoint specializes this same statement; no extra matrix is selected per row.

## 3. Quantifier order is compatible with the original `IndexLe`

The relevant order is:

1. Fix `P,D`, one original hybrid rational scale `q`, one translate set `t`, and the finite short-carrier basis and selected rows `w`.
2. Define the real prime-price function from `D,w,p` alone. Define the finite exceptional set and the total real price `δ` from those same objects.
3. Given a prime and a local place, choose a full mark and the source determinant exponent and matrix. The real price remains the one from step 2.
4. The local matrix clears every permitted twist. The global receiver only needs a matrix for each given twist, which is weaker.

The precise price is

\[
e_p^{\rm marked}
=\frac{129}{D.\mathrm{logB}}D.\mathrm{loss}(p)
\dim_\mathbb C D.\mathrm{Column}\,|w.t|\log p.
\]

It has no place, mark, or twist argument. The local natural exponent `ℓ` is allowed to vary with place and mark; `IndexLe` requires a single real majorant chosen first, and that requirement is met.

`endpoint_nonlevel_matrices` introduces a twist before invoking the stronger endpoint theorem. This does not invalidate the original target: it obtains a matrix that in fact works for all twists, then uses it at the requested twist. The assembled global theorem does not expose a stronger common-matrix statement at the level prime, and the original `IndexLe` does not demand one.

## 4. All prime classes are covered, with one level charge

Let

\[
E=\mathrm{m48ExceptionalPlaces}(D)
=\bigl(\{N\}\cup\{p\in\mathrm{nonsplitPrimes}:\mathrm{IsServed}(p)\}\bigr)
\setminus\{p:\mathrm{isUnmarkedScalePrime}(p)\}.
\]

The actual source establishes `N∈E` because the level prime is not nonsplit. For `p∈E\{N}`, `endpoint_mem` recovers all three needed facts: nonsplit, served, and failure of the unmarked exponent. The last fact makes the original hybrid scale at `p` equal the retained scale required by the endpoint theorem. `exists_isMarked` is used at the current place with the original served and small-prime facts.

The level contributes exactly

\[
L_N=|w.t|c\,\mathrm{allowedLoss}(N)\log N.
\]

Its matrix comes from `m48_level_projected_index` on the same `w.q,w.t,w.y,w.member`. The marked sum is over `E.erase N`, so it cannot charge the level again.

The global receiver handles every prime outside `E` using the existing identity-matrix routes: the eligible unmarked scale; or the ordinary, nonlevel, nonsplit-excluded class. The proof does not silently omit the unserved nonsplit class; the receiver uses its established implication to eligibility of the unmarked scale.

## 5. The global cap is exactly the original cap

Set `T=|w.t|c`. The actual source gives `D.logB≥64`, so

\[
\frac{129}{D.\mathrm{logB}}\le\frac{129}{64}<3.
\]

For every exceptional nonlevel prime, `allowedLoss(p)=3loss(p)`. Nonnegativity of the remaining factors gives

\[
e_p^{\rm marked}\le T\,\mathrm{allowedLoss}(p)\log p.
\]

Together with the one level charge,

\[
\begin{aligned}
\delta
&=T\,\mathrm{allowedLoss}(N)\log N
+\sum_{p\in E\setminus\{N\}}e_p^{\rm marked}\\
&\le T\sum_{p\in E}\mathrm{allowedLoss}(p)\log p\\
&\le T\,D.\mathrm{budget}\\
&\le5\,D.\mathrm{rowDim}\log(1+D.b^2)\,D.\mathrm{budget}.
\end{aligned}
\]

The last line is the original `w.count`; the preceding line is the retained finite-set allowed-loss estimate. There is no enlarged constant, extra logarithm, missing translate factor, or illicit lowering of an already proved `IndexLe` price. A new determinant majorant is constructed and then summed. The source also supplies nonnegativity, so the receiver's bound for every finite prime set is valid.

The integer `n0` is not used to make this arithmetic cap true. The same index argument works for every admissible `w`; exact target cardinality belongs to the short-family construction. This is consistent with the earlier failure of the uniform diagonal construction: the new source controls a non-diagonal determinant index, rather than `n·maximum_depth`.

## 6. The same original family reaches the literal terminal types

`original_target_prefix_exists D` returns a common finite short-column basis and one `w`, with

\[
w.n=\left\lceil(1-4/D.b^2)D.\mathrm{rowDim}\right\rceil.
\]

The explicit tag statement places every selected row inside the original finite translated pool. Every complex embedding has the sharp pointwise norm and covolume bounds. The row basis is truncated through an injective `Fin.castLE`, so independence is preserved. No new local choice enters this construction.

The global source obtains that `w` once, then proves `endpoint_index D w` and `endpoint_price_le_cap D w`. It passes that same `w.y` and that same `δ` into the literal receivers. Discarding the auxiliary basis and tag proof fields from the existential tuple does not select a different row family.

The three displayed conclusions agree with the frozen source-level expectations:

| Root | Literal conclusion reviewed |
| --- | --- |
| `selected_endpoint_target` | One `w,δ`, exact `n0`, explicit level-plus-marked price, original cap, `D.IndexLe w.y δ`, sharp every-embedding covolume |
| `selected_endpoint_index_supply` | `∀ P D, ∃ w δ, δ≤original_cap ∧ D.IndexLe w.y δ`, the definition of `M48SelectedIndexSupply` |
| `selected_endpoint_exact_short` | The original `ExactShort D`: independent family, near-rank, one affordable index, ordinary every-embedding covolume |

The stronger sharp covolume is weakened to the ordinary cap inside the original prefix structure using `2 log d≥0`. No `δ≥0`, `n>0`, or row-positive caller premise is added to the literal target. The construction includes a zero target; positivity used internally by the actual enough-forms supplier is not exported as a new assumption.

## 7. Source elaboration checkpoints, not observed failures

No candidate was compiled for this review. The following are the concentrated places where a first elaboration failure, if any, is most likely to need attention. They are not claimed mathematical errors or measured compiler failures.

| Source expression | Why it needs an actual compiler receipt |
| --- | --- |
| `MarkedEndpointPrice.hraw` | The entire repeated-list sum is normalized by one `simp`/`field_simp`/`ring` block. It must reconcile list replication, `Λ.attach.toList`, natural casts, and `D.m` cancellation. The displayed equality itself is correct. |
| Magnitude obligations `hmf` and `hmp` | They use the actual `HasLogBound` instance calculus and the explicit local upper bound for `p`. The logarithmic inequalities are mathematically sound; instance synthesis and its automation are unexecuted. |
| `hfibNat` and `hcard` | The source uses the exact available finite-fiber counting lemma and marked-cardinality lemma. Natural/real casts and the definitional equality between `card D.Φ` and `D.f` still need elaboration. |
| Determinant norm transport | Its `le_of_dvd` pattern agrees with the existing retained normalization proof. The exact `embValRing`/NNReal coercions and the exponential rewrite need compiler confirmation. |
| `OriginalTargetPrefix.original_short_norm` | It exposes the existing arithmetic calculation with `Data.` qualifiers. The seesaw rewrite and norm proof are source-faithful but elaboration is unexecuted. |
| Dependent prefix projections | The `Fin.castLE` restriction, `A.column_mem` reduction to the canonical set, and final existential tuple rely on definitional reduction of the local basis and `w`. Their mathematical content is direct. |
| Final global sum normalization | This follows the existing `selected_diagonal_index` pattern, with a reducible local `L`. The same finite-set erase identity is used; no source mismatch was found. |

The expected module names are the three assembled `S34Plus` modules. A build must use the recorded dependency-union source, which contains the peer `M48MarkedIntermediate` module, rather than silently reverting to the assigned baseline that lacks this addition.

## 8. Independence boundary and remaining qualification

The inspected new proof bodies do not call the excluded product endpoint `Data.IsMarked.hasType_prod_markOperator_pow` or the old closing Bmu-index supplier. The R3-02 intermediate matrix uses `HasType.prod` of the retained **single-mark** theorem `IsMarked.hasType_markOperator`, and the actual physical marked-integrality bridge. These are substantial B051/B052 arithmetic inputs and retain their attribution. The retained level and identity branches are also material inputs.

This review did not export a Lean dependency graph and cannot certify transitive type/value/structural/instance exclusions or exact declaration origins. Broad source imports may contain excluded declarations without their proof values being used; import presence alone settles neither acceptance nor rejection.

All three candidate modules and their prerequisites still require the prescribed exact-source qualification. This report does not count the mathematical argument as a compiler receipt, alter any original ledger entry, or admit an independent scientific supplier. Original denominator: **186 units, 136 independent expectations, five registries**. Original units promoted by this review: **zero**.
