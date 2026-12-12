# Actual ramified source, integral saturation, and the physical quotient

Research note, 10 December 2026. Authoring lane: R3 S4 / physical source.

## Disposition

The actual source has more integral structure than the existing range definition exposes. The finite central action at the level prime gives a paper proof that the integral ramified columns are exactly the image of the integral columns under the actual ramifying operator. The proof works at primes dividing `N - 1` as well as elsewhere, and it can choose its additive primitive once before all places. It uses free central orbits of the actual column class set, not an assumed integral spectral decomposition.

There is a further source-specific quantitative route: repeat the archived twisted-Hecke coordinate proof on the augmentation module of those central orbits. This changes its dimension factor from `finrank ℂ D.Column` to `finrank ℂ D.ramifiedColumns`. The auxiliary matrices remain integral and invertible even at primes dividing `N - 1`. This is a genuine mathematical reduction of the full-source estimate, but its new coordinate bridge has not been implemented or compiled here. It retains the specialist twisted-Hecke theorem as a mathematical dependency; it is not an independent closure of B051/B052 or S4.

Neither saturation nor the R3-02 quotient identities proves that the extra physical-integrality kernel removes any specified costly layer. No smaller physical depth mass is asserted from that kernel alone.

No Lean, cache download, or proof compilation was run for this note. No source file or other workspace was edited. The mathematical derivations below are paper results to be reviewed before any candidate source is written.

## 1. Immutable source and exact retained inputs

Our source is local commit `9f3451e5a729c85b3550183ef269ab6a4d1befab` in `/workspace/scratch/f681b5158220/repo`. The relevant mathematical files agree with the assigned base `9f62bf89b4e86adcdfea155c2322859bed000bdd`; the previous S4 additions do not alter them.

The peer manifest `/workspace/scratch/8b10e0060ffd/delivery/R3_B051_B052_manifest.json` pins local commit `44964256cab43caaa705f900a0ddccfbbb4cb162`, tree `e968157a3b511dbddf66b42d7417970ad39f7dda`. Its `branch_published` field is **false**. The peer candidate files were read with `git show` at that exact commit, not from its evolving working tree. Its five new roots remain donor-labelled `CANDIDATE_UNCOMPILED`.

| Actual input | File and declarations | Git blob at our source |
|---|---|---|
| Central generators, support, actual ramifying operator | `Zeta23Arithmetic/New/Columns/ChainValuation.lean`: `exists_centralGen`, `centralGen`, `scalarFin_centralGen_mem`, `centralRep`, `ramifyingOp`, `ramifiedColumns`, `mem_columnLevel` | `5e19943564b94919ad45fc27c3cfe852baa5d726` |
| Trivial rational stabilizers at all levels below chosen level | `Zeta23Arithmetic/New/Data/ChosenPlaceLevels.lean`: `classAut_eq_bot_of_le_chosenLevel` | `46c00c6b900e653fc6211b35b013a763eba9e934` |
| Gauges, integral representatives, integral reconstruction | `Zeta23Arithmetic/Lib/Adelic/CuspForms/ClassReps.lean`: `weylGauge_mul`, `weylGauge_le_one_iff`, `exists_reps_integralAbove`, `weylGauge_deltaForm_le` | `92a5eff3218031188a82ac0d2396f106e4774555` |
| Evaluation/reconstruction at free level | `Zeta23Arithmetic/Lib/Adelic/CuspForms/DeltaForms.lean`: `freeLevelEquiv`, `eq_of_eq_on_class_reps`, `levelSpace_smoothFormRep_apply` | `fb4b77a1fbde8c0b86aca2b00e58b1a45a903663` |
| Actual mark operator | `Zeta23Arithmetic/New/Columns/JetExponentBound.lean`: `IsMarked.markOperator`, `IsMarked.not_dvd_gProd_mul_N`, `IsMarked.maxCompactAt_le_columnLevel` | `f69a2b767a116469cfb36ba9d95c2203a4068f2c` |
| Actual integral coordinate proof for marked Hecke | `Zeta23Arithmetic/New/Columns/TwistedHeckeType.lean`: `Columns.hasType_markOperator` | `4fd270d96fde5785c903176e66988ac898fb578f` |
| Injectivity for every multifold twist | `Zeta23Arithmetic/New/Exchange/ChainNorms.lean`: `iotaAtLevel_injective` | `111794a6c0995e4a5e8214be3f209d81ea77cb6b` |

Other exact inputs are `ColumnDefs.lean` (`columnLevel`, `card_piPlaces`, `classAut_columnLevel_eq_bot`), `CrudeModularData.lean` (`integralColumns`), `SphericalHecke.lean` (`map_heckeSplit`, `heckeSplit_mem_levelSpace`), `TwistedHecke/ElementaryDivisors.lean` (`TwistingData.hasType_twisted_hecke`), and `New/Core/ModuleIndex.lean` (`IndexDvd`, `HasType`). The archived arithmetic in these files retains Alpöge / Claude / Anthropic attribution and its stated Apache-2.0 provenance; the new arguments here do not claim independent replacement of those specialist results.

The exact peer files used are:

- `Zeta23Arithmetic/Research/Step4Compression/Continuation/M48MarkedIntermediate.lean`.
- `Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalQuotientFiltration.lean`.

## 2. Objects and the exact saturation claim

Put

\[
K=D.\mathrm{columnLevel}\,0,\qquad
V_0=D.\mathrm{Column},\qquad
L=D.N-1,\qquad I=D.\mathrm{piPlaces}.
\]

For `w : I`, let `z_w = scalarFin (D.X 0) (D.centralGen w)` and let

\[
C_w=D.\mathrm{centralRep}(D.\mathrm{centralGen}\,w),\qquad
R=\prod_{w\in I}(1-C_w)=D.\mathrm{ramifyingOp}\,\mathrm{univ}.
\]

Then `V = R.range = D.ramifiedColumns`. At a fixed prime and place, write `O = embValRing` and `A = D.integralColumns`. In this section, `A ∩ V` means the intersection in the ambient column space, or equivalently its pullback to the actual ramified subtype. It does not mean a new abstract lattice.

The paper proposition is

\[
\boxed{R(A)=A\cap V.}\tag{S}
\]

The global version is also valid. Define the actual global integral column set

\[
A_{\rm all}=\{\psi\in V_0:\ \forall p,\iota,\ \psi\in A_{p,\iota}\}.
\]

There is a single column `ψ ∈ A_all` with `R ψ = φ` for every `φ ∈ A_all ∩ V`. In particular this represents every member of `D.integralRamified` as the ramifying operator applied to a column integral at every place. The statement does not assert that `span O A_all` equals the entire local integral module; that separate localization equality is unnecessary here and has not been proved.

## 3. Authenticate the finite central action

### 3.1 Period and independence

The residue field at `w ∈ piPlaces` has cardinal `N` by `isSplitLevel_piPlaces`. The chosen `centralGen w` is integral and a unit, is supported at `w` and its conjugate, and its residue generates the `N - 1` units. The lower-order implication is literally in `exists_centralGen`; the upper order follows from the finite unit-group order.

It follows that

\[
z_w^L\in K,\qquad C_w^L=1.
\]

For the first claim, apply `mem_columnLevel`. At `w`, the scalar residue is one; at other primes of `piPlaces`, it is one by the support and conjugate-disjointness conditions. Membership in `chosenLevel` follows from `mem_chosenLevel_of_supportedOn` and the fact that these places lie above `N`. The second claim is right `K`-invariance of the column.

For `h = (h_w) ∈ H := (ℤ/Lℤ)^I`, choose representatives `0 ≤ h_w < L` and set

\[
\delta_h=\prod_w z_w^{h_w}.
\]

These are central elements of `Kf` and of `chosenLevel`. Their multiplication is addition in `H` modulo `K`. Conversely, `δ_h ∈ K` forces every exponent to be zero modulo `L`: reduce at each `w` and apply the order-divisibility part of `exists_centralGen`. Thus they identify a subgroup of the normalizer quotient with precisely `H`; this is not an assumption that the adelic generators themselves have finite order.

Let `K+` be the subgroup generated by `K` and the `δ_h`. Centrality gives `K ◁ K+` and `K+/K ≅ H`. Also

\[
K\le K^+\le D.\mathrm{chosenLevel}\le K_f.
\]

The level is open because it contains the open subgroup `K`. The `chosenLevel` bound gives trivial rational stabilizers by `classAut_eq_bot_of_le_chosenLevel`, with exactly the same rank bound used for the column level in the source.

### 3.2 Freeness on actual class sets

Let `Γ = stdRatPoints`. Suppose two translates `Γ g δ_h K` and `Γ g δ_{h'} K` agree. A witnessing rational element belongs to

\[
\Gamma\cap gK^+g^{-1}\subseteq\Gamma\cap g\,D.\mathrm{chosenLevel}\,g^{-1}.
\]

This stabilizer is trivial. The rational element is therefore the identity, and `δ_h δ_{h'}⁻¹ ∈ K`; independence above gives `h = h'`.

Every fiber of `Γ\G/K → Γ\G/K+` is consequently a free `H`-torsor. This is stronger than merely knowing that each `C_w` is invertible or that each single fixed space has small dimension. It authenticates the simultaneous product action needed below.

Choose representatives `r_c` of the `K+` classes. Then

\[
(c,h)\longmapsto r_c\delta_h
\]

is a system of representatives for the original column class set at level `K`.

## 4. Integral coordinates and a division-free primitive

The source's `freeLevelEquiv` identifies columns with Weyl-vector-valued functions on the original class set. In the adapted representatives from §3, the actual `C_w` acts by translation of the `w`-coordinate of `h ∈ H`. There is no rational stabilizer factor or untracked scalar: the representatives differ by right multiplication by `δ_h`, and the remaining discrepancy is in `K`, where columns are invariant.

At a fixed place, the integral coefficient lattice at `r_c δ_h` is the same as the one at `r_c`. Indeed, `δ_h ∈ Kf`, and `weylGauge_mul` identifies their gauges. If the `r_c` are chosen integral above `p`, `weylGauge_le_one_iff` makes this common coefficient lattice exactly a free power of `O`.

For the global statement, choose the `r_c` once without imposing a place-dependent condition. Write `L_c` for the intersection, over all primes and places, of the gauge-integral Weyl vectors at `r_c`. Gauge invariance still makes the same additive coefficient module `L_c` occur at every `h` in its orbit. `weylGauge_deltaForm_le` and the explicit inverse of `freeLevelEquiv` reconstruct a globally integral form from any such family of values. This proves that a single primitive can preserve all local integrality conditions at once.

It remains to solve cyclic differences with arbitrary integral coefficients. For a sequence `x : ℤ/Lℤ → B` in any additive group `B`, let `T` shift forward one coordinate and let `Sx` be its cyclic sum. On `ker S`, define

\[
(Px)(0)=0,\qquad (Px)(i)=-\sum_{0\le t<i}x(t)\quad(1\le i<L).
\]

Then `(1 - T)Px = x`. The final coordinate uses only `Σx = 0`. The formula uses sums and negatives, with no division by `L` and no residue-characteristic restriction.

For the product `H`, apply this primitive successively in the `w` coordinates. Primitives in different coordinates commute and preserve the zero-sum conditions in the other coordinates. Consequently, for arbitrary coefficient modules,

\[
\operatorname{im}\Bigl(\prod_w(1-T_w)\Bigr)
=\bigcap_w\ker S_w.
\]

This equality holds both over `ℂ` and in every integral coefficient lattice. Under the actual coordinates of §3, its field version identifies `V`, and its integral version proves (S).

The construction also gives an actual integral retraction onto `V`: if `P` is the product of the coordinate primitives, then `E=RP` has image `V`, restricts to the identity on `V`, satisfies `E²=E`, and preserves every local integral column module simultaneously. It depends on a chosen system of orbit representatives. It need not commute with the marked Hecke operators.

An immediate dimension identity is

\[
\boxed{L^{|I|}\dim_{\mathbf C}V=(L-1)^{|I|}\dim_{\mathbf C}V_0.}\tag{D}
\]

Each cyclic augmentation module has a basis `e_i - e_0`, `1 ≤ i < L`, and rank `L - 1`. Since `|I| = D.f`, this is the exact fractional factor `((N - 2)/(N - 1))^f`. The identity follows from the free product action, not from the one-sided ramification rank bound in the archived source.

## 5. What saturation does and does not do to the marked filtration

Let `Y` be the actual product of marked Hecke operators, with the original multiplicities and `m`th power, and let `a ≥ 0`.

Every marked operator commutes with the central translations. This follows by applying `map_heckeSplit` to central translation and using `commute_scalarFin`; the scalar factor `p^markExponent` also commutes. Thus `Y` preserves `V` and its local integral lattice `A_R := A ∩ V`.

From (S) one gets the exact image identity

\[
R(YA+p^aA)=Y A_R+p^a A_R.\tag{I}
\]

In particular there is a genuine quotient surjection

\[
A/(YA+p^aA)\twoheadrightarrow A_R/(Y A_R+p^a A_R)
\]

induced by the actual `R`. Applying an existing full-column `HasType` estimate through this map costs no extra factor for ramification. That retains the full-column coefficient; it does not itself make that coefficient smaller.

It is crucial to distinguish (I) from

\[
(YA+p^aA)\cap V\stackrel{?}{=}Y A_R+p^a A_R.\tag{X}
\]

At primes dividing `L`, the integral retraction constructed in §4 is not generally `Y`-equivariant, so saturation alone proves no such equality. The source's R2/R3 preimage lattice is the left side of (X), while the intrinsic ramified `HasType` target is the right side. The right side is always contained in the left side, which is enough to use an intrinsic ramified estimate as a stronger source sufficient condition.

Away from primes dividing `L`, the averaging/reduced-polynomial projector is integral and commutes with `Y`; then (X) is valid. The polynomial fallback is a separate sibling-agent investigation. No inference of (X) at all places is made here.

## 6. A stronger actual ramified `HasType` estimate

This section identifies the concrete new proof needed to turn saturation into a smaller determinant price. Merely invoking `IndexDvd.comap`, `IndexDvd.map`, or complex rank is insufficient.

### 6.1 Proposed statement

For an actual marked prime `l ∈ Λ`, restrict `hΛ.markOperator ⟨l,hl⟩` to the actual subspace `V`. Call the restricted operator `Y_l^R`. Let `A_R` be the local integral ramified module. At every truncation `a`, the proposed strengthened source theorem is

\[
\operatorname{HasType}\bigl(p,A_R,a,Y_l^R,
 (128\,\operatorname{markExponent}(l)\tfrac{\log B}{mp}
    +a/x^{14}+x^{40})\,\dim_{\mathbf C}V\bigr).
\tag{HT-R}
\]

This has the actual type bound's coefficient and replaces only its authenticated coordinate count. It is not inferred by replacing a dimension in the old theorem statement.

### 6.2 Why the archived generic Hecke theorem can supply it

The actual `Columns.hasType_markOperator` proof invokes `TwistingData.hasType_twisted_hecke` with:

- a free coordinate map `f : (X → I → O) →ₗ[O] M`;
- a correspondence source map `src` and local `g` with injective `(src, parahoric coset g)`;
- an arbitrary auxiliary family `u : X × cosets → GL H O`;
- the literal coordinate intertwining identity for the actual operator.

The bound counts `|X| |I|`; its proof does not require the auxiliary matrices `u` to be scalar, diagonal, or trivial.

For the stronger statement, take `X` to be the `K+` class set, and replace the old auxiliary coefficient space by its tensor product with

\[
\mathrm{Aug}=\bigotimes_{w\in I}\ker\bigl(O[C_L]\xrightarrow{\sum}O\bigr).
\]

In its basis of coordinate differences, each element of `H` acts by an integral invertible matrix. Its inverse is the matrix of the inverse group element. This remains true when the residue characteristic divides `L`; it uses no character projector and no division by a group order.

For a marked Hecke correspondence, the prime over `p` is different from the level prime `N` by `IsMarked.not_dvd_gProd_mul_N`. In adapted `K+` class coordinates, its correction element has a well-defined image in `K+/K = H`. Because these central elements commute with the rational and Hecke translations, the correction acts on the `H`-coordinate by a group translation. Its action on `Aug` can be included in the arbitrary auxiliary matrix `u` of the generic theorem, tensoring the existing untwisted coefficient matrix.

The source-index injectivity argument in the archived proof still applies at `K+`: it uses the trivial class stabilizer, containment in `Kf`, and the inclusion of the marked maximal compact subgroup in the level. All three are preserved by passage from `K` to `K+`. For the gauge coordinate argument, choose the `K+` representatives integral above the given `p`; multiplying them by the central `δ_h` preserves that condition.

The new coordinate range is exactly `A_R` by §4, and its coordinate count is

\[
|\mathrm{Classes}(K^+)|\,(L-1)^f\,|\mathrm{WeylIndex}|
=\dim_{\mathbf C}V.
\]

Thus the generic theorem gives (HT-R). This is a paper derivation requiring a new actual coordinate-intertwining proof. The corresponding source has not yet been written, and no existing Lean theorem is being reported as already having this type.

More explicitly, let `a_b` denote a local Hecke representative and choose a correction

\[
r_c a_b=\gamma_e\,r_{c_e}\,k_e,
\qquad k_e=k_e^0\delta_{\alpha_e},\quad k_e^0\in K,\quad\alpha_e\in H.
\]

For every central coordinate `h`, centrality gives the same rational correction and the same source class:

\[
r_c\delta_h a_b
=\gamma_e r_{c_e}\delta_{\alpha_e+h}k'_e,
\qquad k'_e\in K.
\]

Therefore its action on the coefficient function is the archived weight matrix of `γ_e`, tensored with the regular translation by `α_e`. Restricting the second factor to `Aug` gives a matrix in `GL Aug O`. Depending on the basis convention, its transpose or inverse may appear in the displayed `hY` formula; both are again integral and invertible and must be fixed in the implementation.

The central correction is the identity at every place over the marked rational prime `p`, because it is supported over `N ≠ p`. Consequently, removing it from `k_e` does not change any of the archived local calculations that construct `g_e` or the Frobenius-twisted weight factor. The existing auxiliary matrix can be replaced by its tensor product with this augmentation matrix. The bijection `J` in the generic theorem is enlarged by a product reassociation; none of the numerical `HeckeSizes` hypotheses involves the added auxiliary dimension.

This verifies the mathematical interface to the inherited theorem. It does not erase the implementation work: the source currently has neither the adapted `K+` representative equivalence nor the corresponding `hY` declaration.

### 6.3 Exact full-source consequence and scope

Apply `HasType.prod` to the literal repeated marked list on `A_R`, keeping the `m`th power. At `j = D.jetCeil p`, this gives an exponent bounded by

\[
C_{p,\iota,\Lambda}(j)\,\dim_{\mathbf C}V,
\]

where `C` is exactly the same marked coefficient sum displayed in the R3-02 intermediate theorem. The target `Y A_R + p^j A_R` is contained in the old marked ramified preimage, so `m48_marked_physical_integral` applies to the actual scaled projected map at the same retained local valuation of `q`.

For every finite translate set `t` and every eligible caller family from the global integral ramified source, the resulting divisor is

\[
p^{e\,|t|},\qquad e\le C_{p,\iota,\Lambda}(j)\dim_{\mathbf C}V,
\]

with a matrix that may be chosen before all coprime multifold twists by intersecting the physical integral targets, exactly as in the peer theorem. At intermediate `a ≤ j`, the residual scalar remains `p^(j-a)`.

The family may be dependent or empty. The proof uses the whole actual local source, so it includes the global integral source required by `M48Normalization`. Neither the common rational scale nor the ordinary and level-prime costs are changed. A numerical majorant before all places and full marks still needs the actual marked-fiber arithmetic; the dimension factor is independent of place and twist.

By (D), this is strictly smaller than the full-column estimate whenever the corresponding coefficient is positive and ramification is nontrivial. The fractional saving can be very small because `N` is large. It does not by itself establish the required total S4 budget, and it inherits the open specialist status of the twisted-Hecke input.

## 7. The actual additional physical kernel remains unquantified

For every multifold twist `ϑ`, `D.iotaAtLevel_injective ϑ` is proved in the archived source from the theta-chain norm formula. Restricting to rows yields injectivity of `D.Θ ϑ`. Therefore, for any actual joint map `F`,

\[
\ker(\Theta_\vartheta\circ F)=\ker F.
\]

The peer's additional kernel is not an extra field kernel from theta lifting. It comes from passing to the integral physical quotient. With

\[
N_\vartheta=\Theta_\vartheta^{-1}(\mathrm{integralForms}_\iota),
\]

the extra kernel of the quotient map is controlled by `F⁻¹(Nϑ)` modulo `K + ker F`, and at layer `b` by the literal expression

\[
\bigl(F^{-1}(N_\vartheta+bF(A))\bigr)
\text{ mapped into }\ V_{\rm joint}/(K+\ker F+bA).
\]

This can be larger than the field kernel even when theta lifting is injective. The R3-02 theorem gives its exact identity and a filtered-image equality. It gives no lower bound for its size, no generator reduction at any specified depth, and no sum of surviving physical layer costs.

Likewise, source covariance between translates proves equal individual denominator preimages but does not collapse the determinant cost of the union of their image lattices. The exact joint map includes cross-translate cancellation; the size of that cancellation inside the relevant integral filtration is still unmeasured.

## 8. Concrete remaining proof work

The strongest supported new route in this note has two distinct deliverables:

1. Implement the actual free central product action, adapted class coordinates, and integral primitive. This supplies (S), a place-uniform integral ramified retraction, and (D).
2. Implement the vector-valued marked-Hecke coordinate bridge with the central augmentation action in the generic auxiliary `GL H O` factor. This supplies (HT-R) and its full-source determinant consequence.

The first does not certify the second automatically. The second does not supply independent B051/B052 closure or a physical-kernel mass theorem. A claim that the actual extra physical kernel removes the expensive layers would additionally need a new quantitative theorem about its position in the marked filtration, uniformly at the relevant places and twists. No such theorem was obtained in this investigation.

The unformalized obligations are precise:

- Prove `z_w^(N-1) ∈ columnLevel` from the actual finite residue-unit calculation; do not assume the adelic element itself has that finite order.
- Construct the simultaneous normalizer quotient `H`, prove injectivity modulo `columnLevel` using its actual support at the distinct `piPlaces`, and prove `K+ ≤ chosenLevel`.
- Derive the free `H`-torsor description of original class fibers from the actual `classAut_eq_bot_of_le_chosenLevel`. The rank inequality needed by that theorem is the same one already discharged in `classAut_columnLevel_eq_bot` for `D.X 0`; enlargement to `K+` changes only the subgroup premise.
- Transport `freeLevelEquiv` to the adapted representatives, including the exact central-shift formula. Use the actual gauge lemmas to identify the local coefficient lattice and to reconstruct integral forms; no declaration that an arbitrary representation lattice is saturated is enough.
- Formalize the division-free cyclic primitive, its preservation of the other coordinate sum kernels, and its reconstruction in actual columns. This yields the simultaneous all-place retraction and exact saturation.
- Prove the central-cocycle Hecke coordinate formula above and recheck the generic theorem's `hs` injectivity at `K+`. Its proof uses the unchanged marked maximal-compact inclusion and the newly proved trivial stabilizer at `K+`.
- Instantiate the arbitrary auxiliary `GL H O` factor with the augmentation action, including the chosen matrix orientation, and prove the exact coordinate range `A_R` and count `dim V`.
- Only after those declarations are available, use inherited `hasType_twisted_hecke`, the actual mark-operator coefficient bound, and the unchanged physical transfer to derive the stronger whole-source determinant bound.

All structural claims through saturation and the dimension formula are independent of B051/B052. The `HasType` estimate and any determinant cost obtained from it are explicitly conditional on the retained specialist result and on formalizing the new actual coordinate bridge. There are no added axioms, placeholders, or purported compiled declarations in this note.

The source does already justify local finite coordinate lattices through `freeLevelEquiv` and the gauge argument. Consequently, finite generation of the local column module can be used after that actual identification. It must not be justified by complex finite dimension alone, and no argument here treats `embValRing` as a DVR or treats `p` as a uniformizer.

