# Independent semantic review of the tensor continuation

Reviewed on 14 December 2026 by the energy-track implementer, independently of the tensor implementation and expected-consumer authoring. This was a read-only review of the tensor Lean sources, their continuation contracts, and the retained proof text. No tensor Lean source was edited. Compiler, axiom, source-authority, and independent expected-type receipts remain the responsibility of the root/runtime qualification pass.

## Finding

The current tensor continuation supplies genuine universal algebra: an actual polarized-series ring, constructed ordered matrix windows, their signed-slope support and marked-slot cancellation, arbitrary-order commutative bit-polynomial identities, concrete finite tensor operations, and a constructed quotient semiring at a fixed finite set of grouped sites. The inspected declarations have the mathematical scope described below; they do not establish the full original T33 or the general placed-tensor price foundation.

The principal T33 gap is precise. The bit identities live in a commutative ring, whereas the window coefficients are generally noncommuting matrices. The printed bit identity has a specified order of multiplication. It still needs an integral coefficient-extraction proof that preserves that order, followed by actual tag-model and degree-shift-model constructions. Idempotence of one operator does not supply the missing commutation.

The new `placed_tensor_semiring` is an actual construction, not an assumed law package. Its carrier is `TensorClass R S` for fixed finite `S`; the geometric placement and coincident-leg conventions require further connection to this carrier before it can support the general prices in the printed argument.

## Sources inspected

Primary proof text is `research/round8-native-20261214/specification/sources/ERH.pdf`: §4.1 and the beginning of §4.2, printed pp. 27–28; §§19.1–19.4, printed pp. 124–129; §§20.5–20.7, printed pp. 135–141. The original acceptance criteria are in `specification/verification/WORK_PACKAGES.json`, especially T01, T02, T20, T29, T33, and T34. These frozen materials were read from source base `96555f1f47974e1844dbc74b44d289c1f386f297`.

Reviewed native modules are `Digits/BitPolynomial.lean`; `Digits/Windows/{Series,Definitions,Newton,Slope,Cancellation,WindowLaws}.lean`; and `Geometry/{PlacedTensor,TensorOperations,TensorLaws,TensorSemiring}.lean`, all beneath `Zeta23/Step4Compression/Native/TensorComparison/`. The accompanying `continuation/TENSOR_CONTRACTS.md` and `continuation/UPSTREAM_WINDOWS.json` were also inspected. A search of the native tensor continuation found no `ordered_bit_window_identity` or actual tag/shift model construction to complete the missing assembly.

## 1. What the window construction establishes

`Series α R` is the actual coefficient function `Multiset α → R`. Its multiplication is the full multiset-antidiagonal convolution, with multiplicities retained. Consequently a coefficient represents one choice of slots with the stated colors, and repeated colors produce the combinatorial factors required by polarization. The `Ring` instance and `D_mul` are proved for arbitrary rings. There is no division by factorials or restriction to characteristic zero. This agrees with the integral, torsion-compatible role of polarization in ERH §19.2. The infinite series carrier is a coefficientwise extension of the paper's finite slot calculations; each coefficient uses finite sums.

`Definitions.iterate` constructs the inverse factors by actual block masks and products. `Newton.coeff_iterate` supplies coefficient stabilization, and `sandwich` proves `fast * expo * slow = 1`. `Slope.factorization` then proves the two-factor decomposition with actual inverse identities. The input matrices need not commute for these factorization statements. Commutation appears explicitly where derivatives of the exponential insert a specified letter.

The signs and interval endpoints match the printed argument. Matrix row is destination, column is source, and displacement is `t i - t j`. `window_block_slope` states, for positive degree `n`,

\[
na\le t(i)-t(j)<nb.
\]

The interval is `[a,b)`. The lower-side cancellation hypothesis is strict displacement `< a`; the upper-side hypothesis is displacement `≥ b`. In particular, the boundary `b` is correctly outside this half-open window. `window_refine` gives the ordered product `W[a,c) = W[a,b) W[b,c)`, so the faster interval acts first on a vector. It does not commute or reorder the factors.

`D_window_fast` and `D_window_slow` require only pairwise commutation of the **uncut input letters**. `X_mask` and `Y_mask` prove that the marked insertion depends on the corresponding displacement-masked letter, without assuming that the cut matrices commute. `insertWindow_eq` connects this explicit masked formula to the derivative of the constructed window. These are useful actual suppliers for the one-slot argument in ERH Lemma 19.2.

The public `window_slot_zero_of_below` and `window_slot_zero_of_above` have global hypotheses on every nonzero block of the selected letter. The coefficient corollaries quantify over every multiset of remaining slots. The paper's later tag argument sometimes excludes a side piece only **along paths that reach the target region**. That application still needs a path/spectral comparison theorem for the explicit masked formula; global cancellation alone does not assert this target-local conclusion.

The current `window_multilinear` gives an additive homomorphism representing a marked coefficient as a function of `T x` for a fixed commuting family `T` and remaining multiset. It should be consumed with that precise quantification. A complete independently varying family of slots, its substitutions, and its comparison with the physical circuits still need to be connected to this interface.

The full statement of ERH Lemma 19.1 is broader than the present public roots: it includes uniqueness for any constant-one series and arbitrary finite interval partitions. The constructed cutoff factors and refinement identities can supply much of the needed special case, but their existence does not itself assert the complete general uniqueness theorem or the later finite-partition coefficient formula.

## 2. The missing ordered bit identity

`BitPolynomial.lean` proves its identities for every order over `[CommRing R]`. The zero and one factors are explicit finite expressions. Positive-order flatness at every idempotent is genuine, and the positivity assumptions are appropriate: the complementary identity needs `0 < k`, while the paper later uses `k ≥ 2`. The current header correctly describes these results as polynomial congruences preceding the ordered operator construction.

For the printed operator identity, set `T` to a constant matrix letter `M`. In the native notation the coefficient `W_n` comes from `fast t v₀ T`, while `S_n` comes from **`slowFactor t v₀ T`**, not the inverse named `slow`. The required first identity is

\[
S_n=\sum_{i=0}^{n}\binom ni W_iM^{n-i}.
\]

It follows mathematically from `slowFactor = fast * expo`, but its repeated-slot coefficient extraction with the exact binomial multiplicities has not been assembled into a public supplier. Its multiplication order is essential: `W_i` is on the left throughout.

Let `a_i` be the integral coefficient of the printed polynomial `P`. ERH Lemma 19.3 requires

\[
M=\sum_{n=1}^{2k-1}a_nS_n+
  \sum_{i=k}^{2k-1}W_i(c_i I+d_iM),\qquad
c_i=-a_i,\quad d_i=(1+(-1)^i)a_i.
\]

No assertion that `W_i` commutes with `M` is available or needed. The valid bridge proves the integral central-variable/Hasse-coefficient identity in the commutative algebra generated by the single idempotent, evaluates that algebra at `M` in the ambient endomorphism ring, and then multiplies each resulting coefficient on the left by `W_i`. An alternative general-ring theorem with an explicit `Commute M Y` premise would also be a valid intermediate step when `Y` is the formal central variable. A blanket commutative-ring instance for the matrix ring would not be valid.

There is a concrete reason this premise matters. Over integer `2 × 2` matrices, take

\[
M=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
\]

Here `M²=M`, `Y²=0`, and `M+Y` is idempotent. For `P₂(X)=3X²−2X³`, the left side of the commutative expansion is `P₂(M+Y)=M+Y`, while its purported right side is `M`. Thus idempotence alone cannot justify applying the existing commutative expansion to arbitrary noncommuting operators. This is a limitation on a future application, not a defect in the existing theorem with its stated `CommRing` hypothesis.

The remaining coefficient obligations include `a_i = 0` below degree `k`, the exact formula for `c_i,d_i`, the bound `|a_i|,|c_i|,|d_i| ≤ 2·3^(2k−1)`, and `d_(2k−1)=0`. The last equality is what keeps every term to at most `2k−1` letters even though `W_i d_i M` appears to add one letter. The existing factorization/flatness results do not expose all these operator and coefficient-count claims.

Finally, ERH (19.2) requires expansion of the fast coefficient into the **increasingly ordered** product of interval windows, with exact multinomial multiplicities for distributing the distinct slots. `window_refine` is a suitable algebraic precursor, including the final unbounded fast factor through the inverse identities, but this finite coefficient formula and its slot bookkeeping are not yet the claimed T33 root. The circuit size, multidegree, path length, and coefficient-weight bounds of §19.4 remain further suppliers for T34's actual high-digit construction.

## 3. Tag and shift models are different obligations

The original T33 acceptance criterion explicitly distinguishes these models. The paper proves their properties; it does not assume a universal bit operator with both sets of properties.

In the tag model, ERH §20.5.2 constructs angular cuts `D_C` summing to the identity on the virtual spectral algebra. With `D` their column, `Σ` summation, and `M_u` multiplication by a signal, it defines `T_u = D M_u Σ`. The equality `ΣD = 1` yields `T_u T_v = T_(uv)`. This supplies both pairwise commutation and `T_b²=T_b` for an actual bit `b`. The unit in the bit-polynomial identity is the identity on the direct sum; the paper specifically notes that this need not be `T_1 = DΣ`.

That construction has not been supplied by the generic window modules. It needs the actual virtual spectral algebra, its cuts, their product/sum laws, and the comparison between linear cuts and the integral fan splits that introduce fresh labels. The latter comparison is ERH Lemma 20.2. Assigning arbitrary matrices to letters does not prove it.

In the correction/shift model, ERH §20.7 first forms a quotient module of signals by those already known on a profile. It proves directness of the cell submodules and builds an external direct sum of levels `0,…,2k`. Multiplication by a letter raises the level and is zero at the last level. These operators commute, including the boundary levels. A bit's square and the bit itself land in different external level summands, so the bit operator need not be idempotent. The paper uses the previously fixed circuits and window cancellation here, not a second application of the idempotent bit identity.

The native cancellation formulas have the right logical shape for this use: pairwise commutation is explicit, and bit idempotence is not a premise. The missing work is the actual quotient-module and level construction, well-definedness of multiplication, directness/uniqueness of the cell splitting, comparison with every node of the homogeneous integral circuit, the degree/truncation bound, and the pad-displacement theorem giving the strict below-window hypothesis. These are substantive construction proofs, not interchangeable input laws.

There is also a carrier connection to discharge. The current windows are matrices over one ring `R`, whereas the paper permits blocks between different abelian groups and, in the shift model, subquotients of `G_N`-modules. A correct realization in the current homogeneous matrix carrier, or a generalization to dependent additive-homomorphism blocks, is needed. No freeness or common basis of the actual quotient modules should be assumed merely to instantiate `Matrix C C R`.

## 4. Fixed-site tensors and actual placement

The finite-array work is concrete. `BasedTensor R A` separates the coefficient carrier from every alphabet. `restrict` is the full sum of the tensor coefficient times the product of local matrix entries. Identity, composition, coefficient change, tensor product, direct sum, and alphabet pushforward are proved on these arrays. In particular, `pushforward` sums over fibers; it is not confused with coefficient reduction. This agrees with the distinction in ERH §4.1 between reducing coefficients and collapsing label values.

`directSum` uses disjoint coordinate blocks at every fixed site. Its constant-branch and mixed-branch statements are exact. The diagonal `sharedLabel` keeps its alphabet under coefficient change, and its value on a constant assignment uses the correct nonempty-site hypothesis. `tensorUnit` pads the scalar unit by a one-dimensional leg at every site.

The newly inspected `TensorSemiring.lean` bundles actual finite alphabets and coefficients in `FiniteTensor`; defines `Res` using the already proved local-matrix restrictions; takes the mutual-restriction setoid; and constructs operations on its quotient. `placed_tensor_semiring` proves every `CommSemiring` field using the preceding explicit alphabet equivalences. `tensorClass_eq_iff` characterizes quotient equality by actual mutual restriction. This is a real finite-site semiring construction. The quotient relation is not an assumed spectral equivalence.

Its exact scope remains fixed finite `S`. The `PlacedTensor.point : S → V` field is not part of `TensorClass`, and the quotient has no ambient placement argument. `groupingEquiv` and `group` give a genuine coefficient-assignment equivalence, but the current public roots do not connect a noninjective placement to arbitrary linear maps on the entire tensor product of all legs at that point.

This distinction matters. Maps acting separately on each original leg are only a subclass of maps on their grouped tensor-product space. At coincident points, ERH §4.1 permits the latter, including maps that do not factor across the original legs. Conversely, merging distinct geometric points is not a free coordinate reindexing. A continuation must define the actual grouped finite support of a placement and transport the relevant local maps and tensor operations through that construction with the intended geometric meaning.

Further interfaces include reordering placed legs, inserting/removing trivial legs when changing a support presentation, and relating the class of the diagonal shared-label array to the direct sum of the corresponding number of units. Direct sum in the paper requires a chosen finite nonempty support; different choices must retain their geometric meaning rather than being silently identified. The current fixed-site semiring is a valid primitive for that work, but it does not itself establish support-change compatibility or a geometric tensor functional.

Spectral compactness, order-unit/separation arguments, scalar-extension comparisons, movement/width laws, and geometric or local tensor prices remain separate obligations. In particular, the existence of `placed_tensor_semiring` does not discharge T02 or the later common-price construction. The name of this root alone should not close the broader original T01 contract before the placement/grouping connection is reviewed.

## 5. Provenance and dependency boundary

The five window source ports identify `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` and their exact upstream paths. The manifest records the additional two mask declarations from `Clock/Window/API.lean`. I independently recomputed SHA256 for all six retained raw files and for the retained Apache-2.0 license; all matched `UPSTREAM_WINDOWS.json`.

The inspected window imports close over these native window modules and Mathlib. The bit and finite-tensor imports likewise remain in their narrow native/Mathlib closure. Their headers do not claim a final theorem, and no `Criterion`, `WindowTest`, spectral-price law package, or upstream endpoint is imported in this reviewed closure. This source-level finding supplements, but does not replace, root/runtime transitive dependency and axiom qualification.

## Recommended package status

| Package or supplier | Review result |
| --- | --- |
| Universal commutative bit congruences | Actual proved algebraic supplier, with the stated `CommRing` hypothesis |
| Constructed polarized windows and marked-slot cancellation | Actual proved matrix supplier, with explicit commutation of input letters only |
| Fixed-site finite-array quotient semiring | Actual constructed primitive, with quotient equality tied to local matrices |
| Full T33 `ordered_bit_window_identity` | Open: ordered noncommutative coefficient assembly and actual model connection remain |
| Full placed-tensor geometric foundation | Open beyond the fixed-site primitive: actual placement/coincidence/support interfaces remain |
| T34 high-digit construction and later prices/comparison | Open; neither generic window algebra nor the quotient semiring substitutes for their construction proofs |

