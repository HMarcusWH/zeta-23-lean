# Actual short-carrier restriction and the target rank

Status: paper deductions from the identified retained sources and uncompiled R3 candidate sources. No Lean execution, tests, CI, cloud queries, qualification, or scientific admission occurred in this follow-up. The arithmetic attribution remains Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

## 1. Fix the original objects before imposing any local depth test

Fix one arithmetic datum `D : Data P`. Write

\[
C=D.\mathrm{Column},\quad V=D.\mathrm{ramifiedColumns},\quad W=D.\mathrm{rows},
\quad c=\dim_{\mathbb C}C,\quad v=\dim_{\mathbb C}V,\quad r=\dim_{\mathbb C}W.
\]

Choose the positive rational `q` from `exists_hybrid_rational_scale`, one translate set `t` from the actual direct-enough construction, and the original canonical short carrier

\[
S=\{\varphi\in V:\operatorname{IsShort}(e^B,\varphi)\},\qquad B=D.\mathrm{budget}.
\]

`IsShort` requires integrality at every prime and every p-adic embedding, as well as a squared Weyl-norm bound at every complex conjugate and every argument. It is not merely a local integral lattice. `span_short_ramifiedColumns` gives `span_C S = V`. The carrier is a set; a finite common column basis is extracted inside it only after this set is fixed.

For `s ∈ t` put

\[
A_s=q\,D.\mathrm{projectedPoincare}(s):V\longrightarrow W.
\]

The original hybrid ordinary estimate holds on this canonical carrier, for every `s` and every complex embedding:

\[
\|\Theta_1 A_s\varphi\|_\sigma^2\le
\exp(H_{\rm main}-m\,\mathrm{remainder}+\log B_{\rm scale}\,B-2\log d).
\]

Here `log B_scale` denotes the source field `D.logB`; it is not the logarithm of the budget `B`. The new prefix expectation and candidate use the source notation directly to avoid this ambiguity.

## 2. What the actual map-rank estimate implies after restriction

R3-01's `Data.m47_actual_projected_rank_lower_candidate` states

\[
\rho:=\operatorname{rank}A_s\ge(1-\epsilon)c,
\qquad \epsilon=\frac{5001}{1000b^4}.
\]

The scaling by `q` is nonzero and preserves rank. R3-04's actual principal-action identity is stronger than an abstract equality of dimensions:

\[
A_s=\rho_{\rm row}(s)A_1,
\]

where the actual row action is invertible and preserves each local theta-integral lattice. Consequently all `A_s` have the same complex kernel `K_0`, with

\[
\kappa:=\dim K_0=v-\rho\le v-(1-\epsilon)c\le\epsilon c.
\tag{2.1}
\]

Let `S_shallow` be the intersection of **the fixed short carrier `S`** with a simultaneous source-depth or physical-depth condition. Its exponents or total price must be chosen before the local places and permitted twists. Set

\[
U=\operatorname{span}_{\mathbb C}S_{\rm shallow},\qquad
u:=\dim U,\qquad d_U=v-u,\qquad \kappa_U=\dim(U\cap K_0).
\]

Rank-nullity then gives, for every actual translate,

\[
\boxed{\operatorname{rank}(A_s|_U)=u-\kappa_U\ge u-\epsilon c.}
\tag{2.2}
\]

The exact loss relative to the original source is

\[
\boxed{\Delta=\rho-\operatorname{rank}(A_s|_U)
=d_U-\kappa+\kappa_U
=\dim V/(U+K_0).}
\tag{2.3}
\]

In particular,

\[
\max(0,d_U-\epsilon c)\le\Delta\le d_U.
\tag{2.4}
\]

This is the actual useful consequence of R3-01 for a prescribed shallow source. Its near-injectivity says that most missing short source directions become missing image directions; a large loss cannot be hidden in the projected-map kernel. It supplies **no upper bound on `d_U`**. The F1/F2 complex Gram and energy estimates and the F4 ramification-comap estimate do not estimate the intersection of the original norm-bounded carrier with a local denominator filtration.

## 3. Preserve the actual joint kernel and quantify the rank slack

For the fixed original `t`, define

\[
F_t:V^t\to W,\quad F_t((\varphi_s))=\sum_{s\in t}A_s\varphi_s,
\]

\[
r_t=\dim\sum_{s\in t}A_s(V),\qquad
r_{t,U}=\dim\sum_{s\in t}A_s(U).
\]

The exact joint loss is

\[
\boxed{r_t-r_{t,U}=\dim V^t/(U^t+\ker F_t).}
\tag{3.1}
\]

The kernel contains cross-translate cancellation. It is not replaced by a product of the individual kernels. Taking the quotient image of each summand gives the valid sufficient estimate

\[
0\le r_t-r_{t,U}\le |t|\Delta\le |t|d_U.
\tag{3.2}
\]

The original target is

\[
n_0=\left\lceil(1-4/b^2)r\right\rceil.
\]

An arbitrary witness exposed only through `ExactEnough` comes with `r_t ≥ n0`, without a guaranteed positive integer slack. One cannot spend positive rank loss based on that weakened statement alone.

There is a stronger source-faithful fact for the particular original construction. `M23ActualRankReceiver.m23_exact_enough_of_paid_gain` first chooses `t` from `m23_direct_selection` and only then weakens its rank bound. Thus one may fix that same original `t` from the outset with

\[
|t|c\le\frac{80}{19}r\log b+c,
\qquad r_t\ge\left\lceil(1-104/b^4)r\right\rceil.
\tag{3.3}
\]

No new choice per prime or per embedding is involved. Since `r` is an integer and the coefficients are nonnegative,

\[
\left\lceil(1-104/b^4)r\right\rceil-n_0
=\left\lfloor4r/b^2\right\rfloor-\left\lfloor104r/b^4\right\rfloor=:s_0.
\tag{3.4}
\]

Therefore an actual bounded-filtration calculation satisfying

\[
|t|\dim V/(U+K_0)\le s_0
\tag{3.5}
\]

is enough to retain the literal `n0` target. The simpler sufficient condition is `|t| d_U ≤ s0`. The integer quantity `s0` can be zero; no artificial unit of slack is introduced. In a regime where rounding is negligible and `c/r` is near one, this asks for a relative source codimension roughly of size `1/(b² log b)`, whereas the R3-01 kernel proportion is of size `1/b⁴`.

A necessary condition for cheap rows alone to meet the target is

\[
n_0\le |t|(u-\kappa_U)\le |t|u.
\tag{3.6}
\]

It is not sufficient because the actual translated images may overlap. The original count bound yields, when the target is positive,

\[
\frac{u}{c}\ge\frac{n_0}{|t|c}\ge
\frac{1-4/b^2}{5\log(1+b^2)}.
\tag{3.7}
\]

Equations (2.2), (3.1), and (3.5) identify the actual smaller arithmetic question. They do not establish its answer.

## 4. Why full complex rank of the unrestricted shallow lattice is vacuous

At a fixed prime, place, and full mark, R3-04's source lattice has

\[
K_{p,\iota,\Lambda}\supseteq p^{J_p}I_{\rm ram},\qquad J_p=D.\mathrm{jetCeil}(p).
\]

The level-`e` source preimage is

\[
T_e=\{\varphi\in I_{\rm ram}:p^e\varphi\in K_{p,\iota,\Lambda}+\ker A_1\}.
\]

For `0 ≤ e ≤ Jp` it contains `p^(Jp-e) I_ram`. Since integral ramified columns span `V` and this scalar is nonzero, every `T_e` already has full complex span—even `T_0`. A finite simultaneous intersection also has full complex span by multiplying the relevant integer prime powers. The same phenomenon occurs for the physical integral preimage using a uniform clearing exponent.

Such statements do not estimate `span(S ∩ T_e)`. The large multiples might exceed the original ordinary norm bound. The order “intersect with the fixed bounded carrier, then take complex span” is indispensable. Likewise, a cheap value of the joint map on an arbitrary tuple need not be a literal tagged row `A_s φ` with `φ ∈ S`; using such a sum as a replacement row would need a separate original norm and membership argument.

R3-04 also fixes the local place and full mark before choosing its least marked-source depth. The statement alone does not provide a depth selected before all places. The physical preimage equality is uniform in the translate and can be intersected over the required places and twists; doing that is a mathematical quantifier operation, not a supplied quantitative bound.

## 5. A genuine bounded-carrier route: a smaller short core

The parallel actual-source investigation identified additional height slack in the original `ChainValuation` construction. Its exact source inputs are `span_isShort_eq_top` and `ramifyingOp_finrank_comap_and_short`:

\[
C_0=6(N_1d)(fk)^2,\qquad M_{\rm exact}=fk+\operatorname{boxes}(\kappa,k),
\qquad T_{\rm exact}=4^f C_0^{6M_{\rm exact}},
\]

with `M_exact ≤ f(k+a)`. Ramified columns of `IsShort T_exact` span all of `V`. To use the same notation as the parallel `SHORT_CORE_MULTIPLIER_FILTRATION.md`, take the uniform envelope

\[
T_0=4^f C_0^{6f(k+a)}\ge T_{\rm exact}.
\]

Ramified columns of `IsShort T0` therefore also span all of `V`; either threshold is valid, and the larger envelope has simpler uniform arithmetic bounds. These statements are paper specializations of the retained source lemmas, not new qualified Lean declarations in this rank report.

Fix one finite basis `a_j` inside that smaller carrier. If one positive integer `c` satisfies

\[
c^2T_0\le e^B,
\tag{5.1}
\]

then every `c a_j` belongs to the **original** carrier `S`. Integer multiplication preserves all local integrality, and every complex conjugate of the integer has absolute value `c`, so the squared norm gains precisely the factor `c²`. Nonzero scalar multiplication preserves the column span. Hence for the fixed original `q,t`,

\[
\operatorname{span}\{A_s(ca_j):s\in t,j\}
=\sum_{s\in t}A_s(V).
\tag{5.2}
\]

In this bounded-core route the shallow-image rank loss is exactly zero whenever the depth threshold admits all these rows. There is no need to reprove generic greedy selection, and there is no need to use the weaker per-map rank bound to recover the lost directions. This supplies a valid response to the unbounded-multiple trap: (5.1) is the explicit check that keeps the multiples inside the original carrier.

For any proved uniform clearing exponent `h_p`, multiplication by `c` yields the sufficient residual exponent

\[
(h_p-v_p(c))_+.
\tag{5.3}
\]

For the actual least physical depth, the same residual identity can be exact after verifying that the p-free integer factor and its inverse preserve the relevant local integral lattice at every place. The parallel column-depth work owns that stronger argument and the divisor-packing optimization; this report does not replace it with a diagonal maximum.

## 6. The bounded-core route does not repair the expensive uniform certificate

At the established arithmetic fixture `d=9239`, `p=535919`, the retained source bound is

\[
(\ell^{41}-1)B<h_p,\qquad \ell=D.\mathrm{logB}\ge64.
\]

It is a lower bound for the **particular sufficient uniform exponent**, not for the actual least denominator of a row.

Assume the sufficient bounded-core condition (5.1), with `T0 ≥ 1`. Then

\[
v_p(c)\log p\le\log c\le B/2.
\]

Because `log p ≥ 1`, the residual uniform price satisfies

\[
\boxed{(h_p-v_p(c))_+\log p>(\ell^{41}-3/2)B.}
\tag{6.1}
\]

The target has `n0 ≥ r/2` at the allowed scale. Since `log(1+b²) ≤ 3ell`, `ell ≥ 64`, and `ell^41 ≥ ell²`,

\[
\frac{r}{2}(\ell^{41}-3/2)B>15r\ell B
\ge5r\log(1+b²)B.
\tag{6.2}
\]

Thus charging every retained row by this residual uniform exponent still exceeds the whole selected budget, even with zero rank loss and before adding the level charge. The conclusion concerns that construction only. It does not lower-bound actual tested row depths or optimal local matrices, and it does not obstruct the separate stronger non-diagonal source-quotient estimate under investigation.

## 7. Original-carrier target truncation

The companion literal expectations are in `OriginalTargetPrefixExpected.lean`. They preserve one fixed `q`, one fixed original `t`, and a single finite column basis `a` inside the canonical original short carrier. The candidate uses the existing `M48TaggedBasis` and truncates its independent row basis along `Fin.castLE` to exactly `n0`. All rows remain literal images `A_s(a_j)` and retain every-embedding sharp norms and the `−2 n0 log d` covolume gain. No row positivity premise is added, so the empty target is included.

This truncation supplies the actual common carrier needed by a separately proved arithmetic index estimate. It does not supply that estimate. Original units and the denominator `186 / 136 / 5` remain unchanged; no independent scientific supplier is admitted by this note or its uncompiled companion candidate.

## Source anchors

| Input | Precise source identity and role |
| --- | --- |
| R3-01 actual rank | `M47ActualMapRank.lean`, R3-01 head `1c8600954b9caafc8dd8864cf4609f6249a87ad5`, blob `6e8d234e37b3e9e1361396eafa8e441639be89c4`, SHA-256 `8a28a126224622241f14fd06277487044b60390c22e950f0e3bcf9960d44ee8b`; three proposed roots uncompiled, no acceptance |
| R3-04 actual source filtration | `S4/UniversalSourceDepth.lean`, published head `c43b7e9c418659d820be0f735a0bbabd0981698d`, blob `53909caf620e50f153c81e1d9a89db6551f4909c`, SHA-256 `933ef49c7217d900fad13fbadef54a1ae79fffe9e67ac9b3a0fd5d3b4b2ad23c`; uncompiled |
| Original actual translate choice | `Continuation/M47DirectEnough.lean`, `m47_strong_selection_candidate` and `m47_exact_enough_candidate`; `M23ActualRankReceiver.lean` preserves one `t` then weakens its rank inequality |
| Canonical original short set | `New/Columns/ChainValuation.lean`, `IsShort`, `span_isShort_eq_top`, `ramifyingOp_finrank_comap_and_short`, `span_short_ramifiedColumns` |
| Original common scale and sharp norm | `Continuation/M48HybridNormalization.lean`, `exists_hybrid_rational_scale`, `hybrid_short_norm` |
| Actual fixed tagged family | `Continuation/M48TaggedBasis.lean`, `M48TaggedBasisData.lean`, `M48SelectedPrefix.lean` |
| Uniform-exponent diagnostic | `Continuation/M48ServedClearance.lean`, `m48_served_clearance_lower`; `S34Plus/SelectedClearanceObstruction.lean`, `selected_near_half` |

The exact locally read file identities are additionally recorded in `RANK_SOURCE_IDENTITIES.json`. No live state of either peer repository was changed.
