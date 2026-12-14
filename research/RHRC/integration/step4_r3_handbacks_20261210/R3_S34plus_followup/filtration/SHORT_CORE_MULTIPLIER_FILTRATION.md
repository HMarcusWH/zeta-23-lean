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
