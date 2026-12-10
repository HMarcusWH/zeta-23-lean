# R3 S34+ — simultaneous depth-ranked selection

**Source examined:** `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
**Disposition:** new paper derivation and proposed Lean support source; the actual arithmetic depth-rank estimate and the independent selected-index supplier remain open. No result here is a lower bound for the optimal matrix index.

## 1. The source interface permits this selection

The literal `M48SelectedPrefix` in `Continuation/M48SelectedPrefix.lean` requires one positive rational `q` realizing the hybrid valuations, a finite translate set `t` satisfying its count cap, independent rows, the original near-spanning inequality, membership in the actual scaled projected image of integral ramified columns, and the ordinary covolume bound. It does **not** require the selected rows to span the entire original union of projected ranges. That distinction permits rank-truncated selection while preserving the original contract.

Fix one datum `D : Data P`. Take the same `q`, translate set `t`, and short column set `S` used in `m48_selected_prefix_sharp`. Thus

\[
|t|\dim_\mathbb C(\mathrm{Column})\le 5\,\mathrm{rowDim}\log(1+b^2),
\qquad
\dim_\mathbb C\sum_{s\in t}\operatorname{range}(\mathrm{projectedPoincare}_s)
\ge (1-4/b^2)\mathrm{rowDim}.
\]

Every `φ ∈ S` is in `D.integralRamified`, and `hybrid_short_norm` supplies, for every translate `s` and every ordinary embedding `σ`,

\[
\left\|\Theta_1(q\,\mathrm{projectedPoincare}_s\phi)\right\|_\sigma^2
\le \exp(H-mr+L\,\mathrm{budget}-2\log d).
\]

Choose a single finite column basis `a ⊂ S` before any local place or twist. The actual finite candidate set is

\[
\mathcal V=\{z_{s,j}=\mathrm{m48ScaledMap}(D,q,s,a_j):s\in t,\ j\in\mathrm{Fin}(\dim\mathrm{ramifiedColumns})\}.
\]

Repeated equal row values are identified in this finite set. This loses no independent family. The proof of `m48_span_translates` shows that its span is precisely the original sum of projected ranges. Write `R=dim span(𝒱)` and

\[
n_0=\left\lceil(1-4/b^2)\mathrm{rowDim}\right\rceil_{\mathbb N}.
\]

Then `n₀ ≤ R`. If `n₀=0`, the empty family is covered without any positive-dimension assumption. These source facts retain their stated Alpöge / Claude / Anthropic attribution and their existing qualification obligations; this paper derivation does not establish a transitive dependency cut for them.

## 2. A place-independent weight on each actual candidate row

Let

\[
\mathcal E' = \mathrm{m48ExceptionalPlaces}(D)\setminus\{N\},
\qquad h_p=\mathrm{m48ProjectedClearance}(D,p).
\]

For `p ∈ 𝔈′` and `z ∈ 𝒱`, define `e_p(z)` to be the least natural integer `e` such that

\[
\forall\iota:\mathrm{PadicPlace}(p),\ \forall\vartheta:\mathrm{MFoldTwist}(D),
\quad p\perp\mathrm{levelNorm}(\vartheta)
\Longrightarrow \Theta_\vartheta(p^e z)\in\mathrm{integralForms}(\iota).
\]

The actual theorem `m48_clear_projected_row` supplies the witness `h_p`, so this least integer exists and satisfies `0≤e_p(z)≤h_p`. The minimum is over natural prime powers for one row, uniformly over all places and twists. It is not the minimum determinant price for a family.

This definition resolves an essential quantifier issue. The R2 theorem `m48_marked_physical_depth` chooses a source depth after the place `ι` but before the twist. Such a depth cannot simply be used as a pre-place global price. Any source estimate used below must bound `e_p(z)` uniformly in `ι`, or prove the displayed all-place assertion directly. Per-place bounds `e≤jetCeil p` can be raised to the common `jetCeil p` by closure of the integral lattice under multiplication by `p`; consequently the least uniform depth is also at most `jetCeil p`. That optional bound still gives no depth-distribution estimate.

Define the single global row weight

\[
c(z)=\sum_{p\in\mathcal E'}e_p(z)\log p\ge0,
\qquad H_{\max}=\sum_{p\in\mathcal E'}h_p\log p.
\]

All choices of `q,t,a,e,c` precede the selected row family, the local place, and the multifold twist. In particular, selection is performed once using the combined weight, not separately at each prime.

For an independent subset `B⊂𝒱` of cardinality `n`, enumerate its rows as `y : Fin n → D.rows`. At a non-level exceptional prime, the diagonal matrix with entries `p^{e_p(y_i)}` clears those same rows at every permitted place and twist. Its determinant norm is exactly

\[
\exp\!\left(-\log p\sum_i e_p(y_i)\right).
\]

Hence its total non-level price is exactly `Σ_{z∈B}c(z)`. Retain the original translate set `t` in the selected-prefix record and charge

\[
L_N(t)=|t|\dim_\mathbb C(\mathrm{Column})\,\mathrm{allowedLoss}(N)\log N
\]

once, by `m48_level_projected_index`. One may prune unused translates to reduce this charge, but the theorem below does not need or claim an optimum for that additional discrete optimization. Every nonexceptional prime uses the existing identity-clearing branch on the same `q,t,y`.

For each chosen row, the sharp ordinary norm bound above is inherited unchanged. `covolumeSq_le` therefore gives

\[
\mathrm{covolumeSq}(\Theta_1\circ y,\sigma)
\le\exp\!\left(n(H-mr+L\,\mathrm{budget}-2\log d)\right).
\]

The `2n log d` gain is retained. No arbitrary low-cost rows outside the original short carrier have been substituted.

## 3. Exact finite rank-profile theorem

For `0≤n≤R`, let `0=λ₀<λ₁<⋯<λ_m` be the distinct positive values of `c` on `𝒱`, together with zero, and let

\[
\mathcal V_j=\{z\in\mathcal V:c(z)\le\lambda_j\},
\qquad R_j=\dim_\mathbb C\operatorname{span}(\mathcal V_j).
\]

If all weights vanish, take `m=0`; the displayed empty sum is zero. Then

\[
\boxed{\quad
\min_{\substack{B\subseteq\mathcal V\ \mathrm{independent}\\|B|=n}}
\sum_{z\in B}c(z)
=\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)\,(n-R_j)_+.
\quad}
\]

Here `(n-R_j)₊=n−min(n,R_j)` is an integer rank deficit. Equivalently, the finite sum is the integral of `(n−dim span{c≤u})₊` over `u≥0`; the finite sum is the primary exact statement, requiring no analytic integration theorem.

### Proof without an assumed exchange theorem

Start with the empty set and process the nested sets `𝒱₀,…,𝒱_m`. At stage `j`, extend the previously selected independent subset inside `𝒱_j` until its cardinality is `min(n,R_j)`. Each extension step is justified as follows: if the current size is below `min(n,R_j)`, its span has smaller dimension than `span(𝒱_j)`. Consequently some actual vector of `𝒱_j` lies outside its span. Adding that vector preserves linear independence. Finiteness terminates the extension. The final set has `n` rows because `R_m=R≥n`.

At the end of stage `j`, either `n` rows have already been selected or the selected rows span all of `𝒱_j`. In the latter case no later independent extension can add a vector belonging to `𝒱_j`. The final set therefore contains exactly `min(n,R_j)` rows of cost at most `λ_j` simultaneously for every threshold. Its number of rows of cost greater than `λ_j` is exactly `(n-R_j)₊`.

For any other independent `n`-row set `B`, its rows in `𝒱_j` are independent inside a space of dimension `R_j`; thus at least `(n-R_j)₊` of its rows cost more than `λ_j`. The elementary finite layer identity is

\[
\sum_{z\in B}c(z)
=\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)
\,|\{z\in B:c(z)>\lambda_j\}|.
\]

It follows by writing each weight as the sum of the consecutive gaps below it and swapping two finite sums. Every gap is nonnegative, so the rank deficits lower-bound every independent set's cost. The constructed nested selection attains all those lower bounds at once. This proves the formula.

## 4. An actual sufficient criterion for the strict selected-index receiver

Put `C_D=5 rowDim log(1+b²) budget`. With the actual choices in Sections 1–2, the following condition suffices:

\[
\boxed{\quad
L_N(t)+\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)(n_0-R_j)_+
\le C_D.
\quad}
\]

The theorem constructs one independent `n₀`-row family inside the actual short carrier. Its rank meets the original near-spanning threshold, its ordinary covolume retains the sharp gain, and its diagonal local prices work uniformly at all places and twists. The existing `m48_selected_index_of_exceptional_places` then gives `D.IndexLe y δ` with the displayed total `δ≤C_D`. `m48_exact_short_of_selected_index` consumes that exact family. No positive dimension or sign premise is added to the old exact-short type.

This reduction has discharged the simultaneous-selection problem, the norm compatibility, the finite matrix construction, the logarithmic conversion, and the level/identity bookkeeping. What remains is an estimate on the ranks of explicitly defined subfamilies of the actual short candidate rows. That is a depth-distribution obligation, not the original `IndexLe` statement renamed as a hypothesis.

Within this fixed finite candidate carrier and this rowwise diagonal scheme with fixed level charge, the rank-profile condition is necessary as well as sufficient. It is only sufficient for the unrestricted selected-index target: non-diagonal quotient pivots, place-specific cancellations, a different short column basis, or a smaller used translate set can be cheaper. No optimal matrix-index conclusion follows from failure of this condition.

## 5. Two-tier finite bound and its proposed Lean formalization

If `0≤τ≤H`, every candidate has weight at most `H`, and the shallow set `F={z∈𝒱:c(z)≤τ}` has rank `r`, then the same construction gives

\[
\min_{|B|=n}\sum_{z\in B}c(z)
\le \min(n,r)\tau+(n-\min(n,r))H.
\]

For the full original rank `n=R`, this is `rτ+(R−r)H`. It quantifies exactly how much coverage is retained cheaply and how much is completed at the expensive rate. A sufficient full-rank affordability test is therefore

\[
L_N(t)+r\tau+(R-r)H\le C_D.
\]

The proposed Mathlib-only roots `finite_two_tier_basis` and `finite_two_tier_cost` formalize the full-rank statement. They extract a basis of `F`, extend it inside `𝒱`, prove the intersection with `F` still has rank `r`, and split the actual finite cost sum. Their independent literal expectations were frozen in commit `26394c227a22fda9f4a12ee70e70dc8044631836` before the candidate. Their compilation attempt stopped while importing the fixture because the pinned cache lacked `Mathlib/Data/Complex/Basic.olean`; neither candidate was elaborated. The complete multi-threshold optimum above is a paper proof, not a compiled Lean theorem.

## 6. Necessary actual depth-rank tails and the served-prime diagnostic

For a prime `p`, define

\[
R_p(k)=\dim\operatorname{span}\{z\in\mathcal V:e_p(z)\le k\}.
\]

Every independent `n`-row set must contain at least `(n−R_p(k))₊` rows of depth greater than `k`. Thus its rowwise diagonal price satisfies the new distribution-sensitive lower bound

\[
\sum_{z\in B}c(z)
\ge\sum_{p\in\mathcal E'}\log p\sum_{k=0}^{h_p-1}(n-R_p(k))_+.
\]

This follows from the integer identity `e=Σ_{k<h_p}1_{k<e}` and finite sum interchange. The right side need not be attainable: minimizing separately at different primes may choose incompatible rows. The global weighted rank profile in Section 3 resolves that incompatibility exactly for the diagonal scheme.

In particular, at `d=9239`, `p=535919`, the already integrated theorem gives, for positive row dimension and every admissible selected prefix,

\[
C_D L^{39}<n h_p\log p.
\]

Suppose a rowwise depth certificate is affordable. For any `k<h_p`, its low-depth candidate rank must obey

\[
(n-R_p(k))_+(k+1)\log p\le C_D-L_N(t)\le C_D.
\]

If `k+1≥θh_p` for `θ>0`, combining these inequalities yields

\[
\boxed{\quad
\frac{(n-R_p(k))_+}{n}<\frac{1}{\theta L^{39}}.
\quad}
\]

Equivalently, an actual shallow-rank deficit of fraction `ε` at depth fraction `θ` is incompatible with an affordable rowwise certificate whenever `εθ≥L^{-39}`. This is a quantitative requirement on an actual depth distribution. It does not assert that the required rank deficit is present. No values of `R_p(k)` have been computed or proved here; the pair `d,p` alone does not determine `D` or the short row carrier.

At the source lower bound `L≥64`, `L^39≥2^234`. That large scale explains why removing a modest number of full-price rows is insufficient; an actual low-depth spanning estimate must account for almost all required directions at a sufficiently low depth. The strict selected threshold itself may leave no spare rank: the inherited full candidate rank is only known to be at least `n₀`. Filtering even one independent direction therefore requires an explicit rank estimate and cannot be justified by the original near-spanning receipt alone.

## 7. Exact remaining arithmetic task and receiving interfaces

For one common choice of `q,t,a` per admissible `D`, prove either the weighted rank-profile inequality in Section 4, or the two-tier bound in Section 5 with actual `τ,H,r`. The most direct smaller input is a uniform all-place source/physical depth test on a subset of the original short generators together with a lower bound on the span of their actual projected images. The R3-02 bridge may provide the local tests; its per-place depth bound must be converted to the required uniform statement or a separately justified pre-place aggregate price.

No such quantitative depth-rank estimate has been supplied here. Consequently `M48SelectedIndexSupply`, the strict exact-short supplier, `S34P.03`, selected-quotient compatibility, the paired aggregate budget, exact-long/row-positivity inputs, and all RH terminals retain their previous dispositions. Universal S4 is a separate stronger scope. The next join is the named existing selected-index/served-place receiver on the one constructed family; it must not be bypassed with arbitrary scalar witnesses.
