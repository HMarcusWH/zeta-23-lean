# R3-03 follow-up: actual source filtration and affordable marked endpoint

**10 December 2026 — mathematical derivation companion**

Source head: `5770ca598581fe82270b1b0341b921b9beebfbcd`; tree: `e83c46efb4ddd11e9746d7ce26cb0b54c7b84227`.

The new arithmetic conclusion is an affordable non-diagonal determinant bound relative to the retained B051/B052 inputs and the actual R3-02 intermediate matrix. The diagonal depth-profile analysis supplies a separate quantitative description of one fixed bounded short pool; its actual cheap-depth distribution remains open. All eight proposed Lean roots are uncompiled, and no independent supplier or original contract unit is admitted.

Notation: throughout the global comparison, `L = D.logB` and `B = D.budget`. Individual appendices spell out their remaining local notation.

The three complete derivations below are included verbatim from the reviewed notes. They retain source identities, all-place and all-twist limitations, and the distinction between an actual upper certificate and an optimal matrix index.


---

# A. Actual bounded-source rank and target slack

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


---

# B. Actual short-core multiplier filtration

# R3-03 follow-up: an actual short-core multiplier filtration

## Status and source binding

This is a new paper derivation for the actual arithmetic carrier. It constructs one finite row pool before local places and twists, proves an explicit amount of available source-height room, and computes that pool's shallow cost span by integer divisor arithmetic. It does not supply the affordable depth distribution needed for the strict selected-index theorem.

Baseline source is `9f62bf89b4e86adcdfea155c2322859bed000bdd`. The additional translation-invariance interface is the R3-04 candidate `Data.m48_physical_source_preimage_eq` at published peer head `c43b7e9c418659d820be0f735a0bbabd0981698d`. All nine R3-04 roots are explicitly `CANDIDATE_UNCOMPILED`; this derivation does not silently treat that peer head as integrated or qualified. The identity used below has a reviewed mathematical proof through actual integral principal-level translation, not arbitrary complex invertibility.

Principal source files:

- `New/Columns/ChainValuation.lean`: `IsShort`, `span_isShort_eq_top`, `ramifyingOp_finrank_comap_and_short`, `sum_height_mul_kappa_le`, and `span_short_ramifiedColumns`.
- `Lib/Adelic/Transference/MassBasic.lean`: `shortBasisConst = 6 N (f n)^2`.
- `New/Data/AdmissibleData.lean` and `New/Data/Magnitudes.lean`: actual scale inequalities, `f`, `k`, `a`, `budget`, and their magnitude bounds.
- `Continuation/M48HybridNormalization.lean`: the pointwise argument inside `hybrid_short_norm`.
- `Continuation/M48ServedClearance.lean`: actual uniform clearance `h_p`.
- R3-04 `S4/UniversalSourceDepth.lean`: actual translate-invariant source preimages.

Retained attribution is Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

## 1. The structural trap

At a fixed prime and place, write `A` for the integral column module, `K` for the ramified preimage of the marked image plus `p^j A`, and `f₁` for the actual scaled projected map at the identity. Every source depth layer

\[
F_k=\{\phi:p^k\phi\in K+\ker f_1\}
\]

already has full complex span: `p^j A` lies in the zero-depth layer, and nonzero multiplication by `p^j` does not change complex span. This remains true even if almost every vector of any useful bounded short carrier lies outside `F_k`.

Consequently, a statement about `spanℂ(F_k)` cannot be substituted for a statement about

\[
\operatorname{span}_{\mathbb C}\{\phi\in F_k:\operatorname{IsShort}(e^B,\phi)\}.
\]

R3-04 removes dependence of the source test on the translate. It supplies no bound on this bounded intersection. In particular, applying a marked operator to a short source vector has no established ordinary norm bound in the R3-04 module. The full local lattice's span is not the missing arithmetic estimate.

The construction below avoids that trap: every column is proved to remain in the original bounded `IsShort(exp budget)` carrier, before a rank claim is made.

## 2. A smaller actual short core

Fix `D : Data P`, and write

\[
B=D.\mathrm{budget}=faL^3,\quad L=D.\mathrm{logB},\quad X=D.\mathrm{logX},
\]

where `f=D.f`, `a=D.a`, and `k=D.k`. Put

\[
C_0=6(N_1d)(fk)^2,
\qquad M_0=f(k+a),
\qquad T_0=4^f C_0^{6M_0}.
\]

These are actual source quantities, not freely chosen scalar witnesses.

### Proposition 1: the `T₀`-short ramified columns span

\[
\operatorname{span}_{\mathbb C}\{\phi:D.\mathrm{ramifiedColumns}:
\operatorname{IsShort}(T_0,\phi.1.1)\}=\top.
\]

**Proof.** The source has `card(D.X 0)=k`. Its box bound is

\[
\mathrm{boxes}(\kappa,k)
=\sum_\tau\sum_{h<k}h\kappa_\tau(h)\le fa,
\]

by `sum_height_mul_kappa_le`. Hence `kf+boxes≤M₀`. Apply the actual `span_isShort_eq_top` at the column level, with conductor `N₁d` in the different, the existing trivial-stabilizer theorem, and shortness threshold `C₀^{6M₀}`. Its numeric threshold premise is equality.

The ramifying operator has image `D.ramifiedColumns` and sends a source vector of squared-height at most `T` to one of squared-height at most `4^f T`, by `ramifyingOp_finrank_comap_and_short` and `card_piPlaces=f`. Applying this linear operator to the spanning short set proves the proposition. This is the proof underlying the original `span_short_ramifiedColumns`, with its concrete smaller threshold exposed rather than enlarged to `exp B`.

An even smaller exact threshold uses `M₀=kf+boxes(κ,k)`. The coarser displayed `f(k+a)` is sufficient and has simpler arithmetic bounds.

### Proposition 2: at least `B/2` of logarithmic source-height room

The actual scale conditions imply

\[
0\le\log T_0\le fa(12L+2)\le B/2.
\]

Here is an explicit derivation of the new upper estimate. Write `c_P=P.c` to distinguish it from an integer multiplier. The source magnitude bounds give

\[
\log f\le11X+\tfrac15\log L+c_P,
\quad \log k\le5X+3,
\quad\log\mathrm{towerDeg}(s)\le11X+\tfrac15\log L.
\]

Since `N₁=N₀·towerDeg(s)` and `N₀,d≤c_P`,

\[
\log C_0\le43X+\tfrac35\log L+4c_P+8\le L.
\]

The last inequality follows from the actual scale bounds `X≤L/10^{12}`, `c_P≤log L/10^{12}`, and `L≥64`: bound the first and third terms by `L/100` each, the logarithmic term by `3L/5`, and the constant by `L/8`. Their sum is less than `L`.

Also `k≤a`, because `log k≤5X+3≤L+X≤log a`; the middle inequality follows from the same scales. Thus

\[
\log T_0=f\log4+6f(k+a)\log C_0
\le2f+12faL\le fa(12L+2).
\]

Finally `12L+2≤L³/2` for `L≥64`. Positivity and `C₀≥1` give the lower bound. No marked-index, old short-family, filling, or prime-upper theorem is used in this argument.

## 3. Fix one finite multiplier pool

Choose a single finite complex basis `a_j`, `j∈Fin m`, of the ramified column space from the `T₀`-short set in Proposition 1. This basis is chosen once. Define

\[
\mathcal A=\tfrac12(B-\log T_0),\qquad
M=\lfloor\exp\mathcal A\rfloor_{\mathbb N}.
\]

Proposition 2 gives `𝒜≥B/4>0`, so `M≥1` and

\[
M\ge\lfloor\exp(B/4)\rfloor_{\mathbb N}.
\]

For every positive integer `c≤M`,

\[
c^2T_0\le e^B.
\]

Integer multiplication preserves finite-place integrality. At every ordinary embedding, the automorphism fixes the integer `c`, so squared Weyl norms multiply by `c²`. Hence every `c a_j` belongs to the **original** `IsShort(exp B)` ramified carrier. This is an all-embedding assertion, not a bound at one preferred embedding.

Fix the original rational `q` with its exact hybrid valuations and the original translate set `t` with its count and coverage receipts. Form the one finite pool

\[
\boxed{\quad
E=\{qP_s(ca_j):s\in t,\ j\in\mathrm{Fin}(m),\ 1\le c\le M\}.
\quad}
\]

The pool is fixed before a cost threshold, local place, or multifold twist is chosen. It lies in the actual original short-row carrier. Each fixed-`c` subpool spans

\[
V_t=\sum_{s\in t}\operatorname{range}(qP_s),
\]

because nonzero scalar multiplication does not change the span of the basis `a`. In particular `span(E)=V_t`. One can also choose a different positive multiplier `c_j≤M` for each basis column: the columns `c_j a_j` are still a basis, so their translated images still span the same `V_t`.

This is an instantiation of the existing finite-pool receiver; it is not a claim that an arbitrary previously chosen finite pool already contains these multiples. The bounded source carrier, rational scale, and translate set are preserved; the finite pool is explicitly constructed once inside that carrier.

### Ordinary norm interface that must be exposed

The public baseline `hybrid_short_norm` is existential in its set `S`. Its proposition alone does not say that **every** `IsShort(exp B)` column satisfies the row bound. Its proof, however, explicitly uses the full set `{φ | IsShort(exp B) φ.1.1}` and proves the row estimate pointwise. A follow-up source module must expose that actual pointwise lemma (or the explicit whole-set version), using the same seesaw/norm argument and the same hypothesis on `log q+log d`.

For every row in the displayed pool, it then gives

\[
\|\Theta_1(qP_s(ca_j))\|_\sigma^2
\le\exp(H-mr+LB-2\log d).
\]

Thus any independent selected subfamily keeps the sharp `−2n log d` covolume gain. This pointwise exposure is an interface join, not a new depth-distribution estimate.

## 4. Exact arithmetic depth shift on this pool

Let `𝔈′=m48ExceptionalPlaces(D)\{N}`. For an actual row `z`, define `e_p(z)` to be the least natural exponent clearing `z` at every p-adic place and every allowed twist. For original integral source rows it exists and is at most `h_p=m48ProjectedClearance p`, by the baseline actual clearing theorem.

The R3-04 source-preimage equality gives

\[
e_p(qP_s\phi)=e_p(qP_1\phi)
\]

for every translate. The quantifier is uniform in places and twists: apply the actual preimage identity separately at each place and twist, then take the same universally quantified clearance predicate.

### Proposition 3: exact integer-multiplier law

For every integer `c>0`,

\[
\boxed{\quad e_p(cz)=(e_p(z)-v_p(c))_+.\quad}
\]

**Proof.** Write `c=p^u v`, where `u=v_p(c)` and `p∤v`. At every p-adic place, both `v` and `v⁻¹` belong to the embedding valuation ring. The actual theta-integral module is therefore invariant under multiplication by `v`. Linearity of the actual theta map gives, for every natural `k`,

\[
p^k(cz)\text{ clears everywhere}
\quad\Longleftrightarrow\quad
p^{k+u}z\text{ clears everywhere}.
\]

The original all-place clearance predicate is upward closed in its exponent. By leastness, the right side is equivalent to `e_p(z)≤k+u`. Its least natural solution is `(e_p(z)−u)₊`. This proof does not choose a different integer for different places or twists.

This exact law concerns least natural prime-power depths of individual rows. It is not a determinant-optimality statement.

## 5. Divisor packing computes the best cost per core column

For each fixed core column, put

\[
d_{p,j}=e_p(qP_1a_j),\qquad
D_j=\prod_{p\in\mathcal E'}p^{d_{p,j}},\qquad H_j=\log D_j.
\]

All these quantities are fixed before local places and twists. Define

\[
g_M(D)=\max\{g\in\mathbb N:g\mid D,\ 1\le g\le M\},
\qquad \omega_j=\log D_j-\log g_M(D_j).
\]

The maximum exists because `D≥1`, `M≥1`, and the divisor 1 is admissible. By Proposition 3, the combined non-level cost of the row `qP_s(ca_j)` is exactly

\[
\sum_{p\in\mathcal E'}(d_{p,j}-v_p(c))_+\log p
=\log D_j-\log\gcd(D_j,c).
\]

Consequently, its minimum over `1≤c≤M` is precisely `ω_j`: the gcd is an admissible divisor and never exceeds `g_M(D_j)`; choosing `c=g_M(D_j)` attains equality. A single column multiplier solves the joint prime allocation. There is no independent per-prime family choice.

### Quantitative packing bound from the actual prime support

Every prime in `𝔈′` is in the actual nonsplit set, hence is strictly below `x₁`. If `D_j≤M`, choose `c=D_j` and get `ω_j=0`.

If `D_j>M`, let `g=g_M(D_j)`. Some prime `p` divides `D_j/g`; since `gp` is another divisor of `D_j`, maximality gives `gp>M`. As `p<x₁`,

\[
\log g>\log M-\log x_1,
\qquad
\boxed{\quad\omega_j<H_j-\log M+\log x_1.\quad}
\]

Thus the construction uses at least `log M−log x₁` of the available source-height room whenever the total depth exceeds that room. With the floor loss made explicit,

\[
\log M\ge\mathcal A-\log2\ge B/4-\log2,
\]

since `floor y≥y/2` for `y≥1`. This gives the concrete upper bound

\[
\omega_j\le\max(H_j-\mathcal A,0)+\log x_1+\log2,
\]

with the stronger exact-zero branch whenever `D_j≤M`. This is an actual arithmetic gain on the original short carrier, without changing `q`.

## 6. Exact low-cost span identity

Give every actual row in `E` its global cost `C(z)=Σ_{p∈𝔈′} e_p(z) log p`. For a real threshold `τ`, define the source subspace

\[
U_\tau=\operatorname{span}_{\mathbb C}\{a_j:\omega_j\le\tau\}.
\]

Then the fixed pool has the exact shallow-span description

\[
\boxed{\quad
\operatorname{span}_{\mathbb C}\{z\in E:C(z)\le\tau\}
=\sum_{s\in t}qP_s(U_\tau).
\quad}
\]

**Proof.** If `z=qP_s(ca_j)` has cost at most `τ`, minimality of `ω_j` gives `ω_j≤τ`, so `a_j∈Uτ` and `z∈qP_s(Uτ)`. This proves one inclusion after taking spans.

Conversely, if `ω_j≤τ`, the single multiplier `g_M(D_j)` produces, for every translate `s`, a row in the fixed pool of cost exactly `ω_j`. This multiplier is nonzero, so the line spanned by that cheap row also contains `qP_s(a_j)`. These vectors generate the right side, proving the reverse inclusion.

The identity converts the potentially enormous multiplier/translate pool into a finite list of actual core-column depth products and an explicit divisor calculation. It has not assumed any shallow rank. It also shows precisely where the remaining arithmetic is located: the distribution of `D_j` on a short source basis, and the rank of the actual projected images of those selected columns.

If every `ω_j≤τ`, then `Uτ` is the whole ramified space, so the shallow rank is the full original rank `dim V_t`. The original `t` coverage yields `dim V_t≥n₀`. An independent family of exactly `n₀` rows can therefore be selected from that same shallow pool, with all original carrier/norm data intact. No positive-dimension assumption is added.

More generally, any proven lower bound for the actual rank on the right feeds the exact rank-truncated receiver. It must remain a rank of this bounded short pool, not the full complex span of an unrestricted local lattice.

## 7. A completely explicit full-rank threshold, and its limit

Let

\[
A_h=\prod_{p\in\mathcal E'}p^{h_p},\qquad
\tau_h=\log A_h-\log g_M(A_h).
\]

Every `D_j` divides `A_h`. Choosing the common multiplier `g_M(A_h)` gives each core column residual cost at most `τ_h`, by exponentwise comparison. Therefore the exact shallow rank of the fixed pool is already the full original rank at `τ_h`:

\[
\dim\operatorname{span}\{z\in E:C(z)\le\tau_h\}=\dim V_t.
\]

This is an unconditional actual rank-profile upper estimate, conditional only on the source/peer interfaces' mathematical correctness and eventual qualification. It supplies one actual `n₀`-row family with same-family price at most `L_N(t)+n₀τ_h`. A sufficient cap test is therefore `L_N(t)+n₀τ_h≤C_D`. No source-wide universal S4 supplier is claimed.

The served fixture shows why this explicit bound is still too coarse. Since `T₀≥1`, every permitted integer multiplier satisfies `log c≤B/2`. Thus at `p=535919`, the residual **uniform sufficient** exponent obeys

\[
(h_p-v_p(c))_+\log p
\ge h_p\log p-B/2
>(L^{41}-3/2)B.
\]

For every admissible positive-dimensional selected prefix, `n≥rowDim/2`; with `L≥64`, this uniform residual full-row price remains above the literal cap. This excludes the displayed fallback certificate, not the actual optimized `ω_j` profile. The true individual depths may be much smaller than `h_p`.

## 8. Difference from R3-04, and the exact missing estimate

R3-04's integer-rescaling discussion changes the common rational scale from `q` to `cq` and pays from the canonical retained-versus-hybrid exponent credit. Here `q` and all its prescribed valuations remain unchanged. The source column is multiplied by an integer while staying inside the original bounded short carrier; this pays from the independently exposed short-core height room `B−log T₀`. Different columns may use different integers, fixed together before every place and twist, without losing the source basis or projected coverage.

No cheap short basis for the marked lattice has been fabricated. The actual remaining problem is to bound the depth products `D_j` of an appropriately chosen `T₀`-short basis, or to bound the projected ranks of those columns with small divisor-packed residual `ω_j`. The R3-04 translate invariance reduces the number of source tests but does not estimate those products. The retained local `HasType` estimate alone is not a statement about the all-place bounded short-core intersection.

The new contribution is a source-specific arithmetic height/depth tradeoff and an exact rank-profile identity on one fixed finite pool. The strict affordability supplier, independent short receipt, selected quotient, paired aggregate budget, and original terminal claims remain open until an actual affordable profile or a different valid determinant construction is supplied and qualified.

## 9. Formalization split

No Lean process was launched for this follow-up. No shared repository or peer source was edited. The proposed literal interfaces in `ShortCoreMultiplierExpected.lean` are definitions of propositions for review; they are not proved theorem declarations or registered roots.

The arithmetic pieces to implement are: explicit short-core spanning; the `log T₀≤B/2` bound from actual scales; natural-integer all-embedding shortness preservation; the pointwise hybrid row norm exposure; uniform-depth translation and integer-shift laws; finite divisor optimization and its prime-support loss; and the fixed-pool span identity. The R3-04 identity must be imported only after exact peer integration or retained as an explicit conditional interface, with its source head recorded.

## 10. Companion non-diagonal affordability result

The diagonal depth-product profile `D_j` and its optimized residual prices `ω_j` remain unpriced by this note. A companion derivation, `../quotient/ENDPOINT_AFFORDABILITY_DERIVATION.md`, now supplies a different actual determinant upper bound: the raw marked endpoint cost is at most `(129/logB) loss(p) dim(Column)`. Relative to the retained B051/B052 arithmetic and R3-02 intermediate-family matrix interface, its logarithmic prime prices, together with the level charge paid once, fit the original selected-family cap. The independent mathematical audit is `../audit/ENDPOINT_MATH_AUDIT.md`. Lean qualification, transitive dependency exclusion, and independent supplier status remain open.

The endpoint matrix is universal in eligible caller rows. It can therefore be applied to the same fixed independent `n₀` subfamily of the finite multiplier pool constructed here, with the original `q`, `t`, source membership, and ordinary norm bound. There is no need to change the pool or to select different rows at different primes, places, or twists. This does not improve the diagonal profile or contradict its uniform-clearance obstruction; it supplies a non-diagonal matrix certificate for that same family.


---

# C. Actual marked endpoint affordability

# R3-03 follow-up: actual marked endpoint affordability

## Finding and qualification boundary

The R3-02 intermediate-family certificate does give an affordable actual
non-diagonal family certificate at its endpoint, relative to its retained
B051/B052 arithmetic inputs.  The generic physical quotient filtration alone
does not determine invariant factors, but those invariant factors are not
needed for this upper bound.  The actual source certificate already bounds a
determinant divisor; the missing all-place arithmetic comparison is small.

A direct comparison of the original repeated marked-fiber sum proves the
stronger bound

\[
C_\Lambda(j_p)\leq \frac{129}{L}\,
\operatorname{loss}(p)\,c,
\qquad L=D.\mathrm{logB},\quad c=\dim_{\mathbf C}D.\mathrm{Column}.
\]

This compares the raw sum itself.  It does not invoke
`Data.IsMarked.hasType_prod_markOperator_pow` or
`Data.exists_indexDvd_Bmu_divisible`.  Both names are explicitly forbidden by
the strict selected-index conditional terminal checker
`verification/step4-pr333/qualify_selected_index.py`.

The strict numerical improvement is new relative to the excluded endpoint
bound `3 * loss(p) * c`.  It still uses the R3-02 certificate, whose source
uses the retained `Data.IsMarked.hasType_markOperator`, `HasType.prod`, the
actual marked physical-integrality bridge, and `IndexDvd.sup`.  Those retained
specialist inputs are not independently reconstructed here.  No compilation,
four-channel dependency closure, forbidden-origin check, alternate proof, or
scientific admission follows from this paper derivation.

## 1. Literal source data

Use the R3-02 checkout at
`/workspace/scratch/8b10e0060ffd/repo`.  Its relevant source files are:

| Source | Used fact |
| --- | --- |
| `New/Data/AdmissibleData.lean` | The exact scale conditions, `a`, `budget`, and `m_mem` |
| `New/Data/Magnitudes.lean` | The bounds for `f`, `m`, `a`, and `c_ge` |
| `New/Exchange/CrudeModularData.lean` | `markExponent`, `IsMarked`, and `IsFullMark` |
| `New/Curve/LiveSum.lean` | The exact `loss` and `jetCeil` definitions |
| `New/Columns/JetExponentBound.lean` | `IsMarked.card_le`, `le_loss`, and full-mark existence |
| `New/Columns/MarkedPrimeType.lean` | The raw single-mark `HasType` estimate |
| `Research/Step4Compression/Continuation/M48MarkedIntermediate.lean` | The actual same-family determinant divisor and residual clearing |
| `New/Columns/SizeEstimates.lean` | `allowedLoss` and its finite-sum logarithmic bound |

The first six `New/` paths in this table are under `Zeta23Arithmetic/`, as is
the continuation module.  In particular, `allowedLoss` is in
`New/Columns/SizeEstimates.lean`, not an endgame file.

Fix a prime `p`, an original `PadicPlace p`, and a full mark `Lambda`.  Put

\[
X=D.x,\quad A=D.a,\quad m=D.m,\quad f=D.f,
\quad j=\left\lceil\frac{2mfA}{p}\right\rceil_+.
\]

Let `A_lambda = D.markExponent lambda`.  The raw expression in R3-02 is

\[
C_\Lambda(j)=
m\sum_{\lambda\in\Lambda}
\left(\frac{128 A_\lambda L}{mp}
       +\frac{j}{X^{14}}+X^{40}\right)c.
\]

This is literally the sum over the flattened list consisting of `m` copies
of `Lambda.attach.toList`.  No source dimension or translate factor has been
discarded.

## 2. Marked fibers and exact algebra

The definition is

\[
A_\lambda=A\,\#\{\tau\in D.\mathrm{tops}:
                  D.\mathrm{inducedPlace}(\tau)=\lambda\}.
\]

The fibers for distinct marked primes are disjoint.  Therefore

\[
\sum_{\lambda\in\Lambda}A_\lambda
=A\,\#\{\tau\in D.\mathrm{tops}:
                D.\mathrm{inducedPlace}(\tau)\in\Lambda\}
\leq Af.
\]

The existing elementary marked-set lemma gives `#Lambda <= f`.
The primality assumption gives `p > 0`; admissible data gives `m > 0`.
Cancellation of `m` in the first term consequently gives

\[
C_\Lambda(j)\leq
\left(\frac{128AfL}{p}
      +mf\left(\frac{j}{X^{14}}+X^{40}\right)\right)c.
\tag{1}
\]

Since the argument of the natural ceiling is nonnegative,
`j <= 2 m f A / p + 1`.  Thus the coefficient of `c` in (1) is at most

\[
\frac{Af}{p}
\left(128L
 +\frac{2m^2f}{X^{14}}
 +\frac{mp}{AX^{14}}
 +\frac{mpX^{40}}{A}\right).
\tag{2}
\]

Both (1) and (2) remain valid when the marked set is empty or the column
dimension is zero.  The proof multiplies inequalities by the nonnegative
column dimension; it never divides by that dimension.

## 3. Checking the actual scale inequalities

Set `u = D.logX`, `v = D.logX1`, `z = log L`, and `c0 = P.c`.
The stored scale assumptions include

\[
10^{12}c_0\leq z,\qquad
100z\leq u,\qquad
10^6u\leq v,\qquad
10^6v\leq L.
\]

The source proves `c0 >= 64`.  In particular `z`, `u`, and `v` are positive,
`X >= 1`, and `L >= 129` (indeed vastly larger).  The separate condition
`6 log v <= z` is not needed for this comparison.

The actual source upper bound for `f` is

\[
f\leq e^{11u+z/5+c_0}.
\]

It is **not** `f <= X^11`.  Combining the correct bound with
`m <= 2 exp(u/2)` gives

\[
m^2f\leq4e^{12u+z/5+c_0}\leq e^{14u}=X^{14}.
\tag{3}
\]

For example `log 4 < 2`, `c0 <= z / 10^12`, and `100z <= u`
make the exponent comparison in (3) immediate.  These are also a direct
instance of the existing logarithmic-size calculus.

Marked data includes `p < X1 = exp(v)`, and `a` is the roundup of `X b`.
Hence `A >= exp(L+u)` and

\[
mpX^{40}\leq2e^{40.5u+v}\leq e^{L+u}\leq A.
\tag{4}
\]

The middle inequality follows from
`log 2 + 39.5 u + v <= L`, using the displayed scale assumptions.
Since `X >= 1`, (4) also implies `mp <= A X^14`.

Consequently the three error terms in (2) are at most `2`, `1`, and `1`.
Since `L >= 4`,

\[
C_\Lambda(j)\leq
\frac{Af}{p}(128L+4)c
\leq129\frac{AfL}{p}c.
\tag{5}
\]

The exact source definition is

\[
\operatorname{loss}(p)=fL^2\frac{A}{p}
  \begin{cases}m&\text{if `IsShortPrime p`,}\\1&\text{otherwise.}\end{cases}
\]

The established `Data.le_loss` gives `f L^2 (A/p) <= loss(p)`;
on a served prime this is equality.  Multiplying by the nonnegative
`129/L` converts (5) to

\[
\boxed{C_\Lambda(j)\leq\frac{129}{L}\,
                    \operatorname{loss}(p)c.}
\tag{6}
\]

This is uniform in the original place and chosen full mark.  Since `L > 129`,
the new raw bound is less than `loss(p)c` whenever that last quantity is
positive.  No strict positivity is required in its theorem statement.

## 4. The actual non-diagonal matrix and its logarithmic price

Keep the caller's original rational `q` with

\[
\|q\|_p=\|p\|_p^{D.\mathrm{retainedScaleExponent}(p)}.
\]

Let `t` be the original finite set of translates and let every row `y_i`
belong to the actual image of `t` and `D.integralRamified` under
`(q : complex) * D.projectedPoincare`.  The endpoint `a = j` in
`Data.m48_marked_intermediate_family_matrix` supplies a natural integer
`ell` and an actual matrix `B` over `embValRing` with

\[
\ell\leq C_\Lambda(j),\qquad
\det B\mid p^{\ell\#t},\qquad
\Theta_\vartheta\left(\sum_k B_{ik}y_k\right)
\in\mathrm{integralForms}(\iota)
\]

for every permitted multifold twist, all using the same matrix.  The residual
power is `p^(j-j) = 1`, so no rank-times-residual term remains.

Define the real price, before choosing the original place or its full mark,

\[
\rho_p(t)=\frac{129}{L}\,
           \operatorname{loss}(p)c\,\#t\,\log p.
\tag{7}
\]

If `det B * d = p^(ell #t)`, then `d` is in the valuation ring and its
valuation norm is at most one.  Thus

\[
\|\iota_p(\det B)\|
\geq p^{-\ell\#t}
\geq\exp(-\rho_p(t)).
\tag{8}
\]

The factor `log p` in (7) is essential.  The result is a fixed real upper
price for a possibly place-dependent integer `ell` and matrix.  Uniformity
of that price does not assert that the same matrix or `ell` works at all
places.  Within each place, the R3-02 matrix is chosen before all permitted
twists, which is stronger than the existential order in `IndexLe`.

These are actual source determinant upper bounds, not statements about an
arbitrary optimum of `IndexLe`.  The matrix may be non-diagonal.  There is no
claim that a rowwise diagonal certificate attains (7).

## 5. Joining the original global budget

At a nonsplit prime `p`, the actual source allowance is
`allowedLoss(p) = 3 loss(p)`.  Therefore (7) equals

\[
\rho_p(t)=\frac{43}{L}\,\#t\,c\,
              \operatorname{allowedLoss}(p)\log p.
\]

Because `43/L <= 1`, it fits the original allowed prime charge.  The global
cap comparison needs only `L >= 43`; the easily available `L >= 64` suffices.
The stronger observation that the new raw bound is below one unit of loss
uses `L > 129` and is not needed for the global conclusion.  The hybrid
scale equals the retained scale on the non-unmarked branch.  On the unmarked
branch the existing actual integrality theorem supplies zero price.  Outside
the exceptional finite set the unit-scale theorem also supplies zero price.

At `p = N` use exactly one existing level charge

\[
\#t\,c\,\operatorname{allowedLoss}(N)\log N
=\#t\,c\,(4mfb)\log N.
\]

The source proves `N` is not in the nonsplit set.  Thus there is no overlap
between this level charge and (7).  The full sum is bounded by

\[
\#t\,c\sum_p\operatorname{allowedLoss}(p)\log p
\leq\#t\,c\,D.\mathrm{budget}.
\tag{9}
\]

For the original selected family, the geometric translate bound

\[
\#t\,c\leq5\,D.\mathrm{rowDim}\log(1+D.b^2)
\]

turns (9) into the literal old cap.  It consumes no `n log d` slack and does
not alter the strict cap or add a sign premise on its `delta` witness.

The matrix theorem handles every eligible finite family, including a prefix
of length

\[
n_0=\left\lceil(1-4/D.b^2)D.\mathrm{rowDim}\right\rceil_+.
\]

An independent original selected family with the existing near-span bound
has at least `n0` rows, so restriction to this prefix preserves independence,
the same `q` and `t`, membership, and every original complex-embedding norm
bound.  The price does not need a rowwise cheap-subspace-rank assumption.
This does not assert that the prefix minimizes any cost: the uniform
source-lattice certificate already suffices for it.

## 6. What remains open

The physical quotient source establishes a quotient map with an exact kernel;
it does not compute the actual physical invariant factors.  Such an exact
profile could improve this bound but is not necessary for affordability (9).
Individual translate kernels can also be compared using the actual orbit
representation, but joint translated images can have additional relations;
translation covariance does not permit deleting `#t` from the present bound.

The new source route avoids the two excluded closing endpoint declarations.
Its direct dependency route is

`raw single-mark HasType` -> `HasType.prod` ->
`R3-02 intermediate family matrix` -> `(6)` -> `(8)`.

The physical side additionally retains the B051 marked gauge and B052
deep-form/projector arithmetic through `m48_marked_physical_integral`.
The historical reconstruction boundaries of those specialist theorems remain
open.  Direct source inspection is not a substitute for checking transitive
type/value/structural/instance closure.  All new proof source is to remain
`CANDIDATE_UNCOMPILED` until the pinned fixture-first checks actually pass.

Mathematical affordability relative to retained arithmetic and independently
qualified Step-4 supply are consequently different statuses.  The former
has the source-specific derivation above.  The latter is not claimed.
