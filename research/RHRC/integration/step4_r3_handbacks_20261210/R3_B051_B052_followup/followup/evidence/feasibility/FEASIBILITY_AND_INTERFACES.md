# R3-02 follow-up: actual-data feasibility, retained endpoint cost, and peer interfaces

**10 December 2026. Research/source inspection only. No scientific admission.**

The inspected R3-02 source head was `44964256cab43caaa705f900a0ddccfbbb4cb162`. The follow-up fixtures were subsequently frozen by the root task in `2e26ddff801870ba36966f375a496456e6d1a59f`. This note does not claim that a candidate or fixture compiled. It separates an actual arithmetic `Data` fixture, a uniform retained determinant certificate, and a measured physical quotient profile.

## 1. Findings

1. The source defines the served parameters `N₀ = 18480`, `d = 9239` and proves statements about the prime `535919` **for an arbitrary `D : Data m48ServedParameters`**. It does not supply a materialized instance of that `Data`, numerical representatives of its lattices and maps, or the selected short row carrier. The pair `(9239, 535919)` is not a datum on which a matrix/profile computation can be run.
2. The retained source contains an eventual existence theorem for admissible `Data`. This is a genuine distinction from nonexistence: an abstract choice of a datum is available in the mathematical source, but no effective finite fixture or executable construction of the requested matrix data has been supplied or qualified here.
3. There is a source-specific retained endpoint route to an affordable **non-diagonal determinant certificate**. Its decisive input is the full `HasType` conclusion for the marked operator, including the actual `IndexDvd` witness. The endpoint charge is `allowedLoss(p)·dim(Column)`, not the scalar full-row clearing charge. Pullback and `IndexDvd.sup` transport this endpoint certificate to the actual physical caller family. This does not prove a new independent B051/B052 supplier or identify a quotient-depth mass.
4. The peer S34+ source gives a precise two-tier sufficient cost/rank receiver. Its stronger rank-truncated multilevel formula is a paper result. All 20 newly proposed peer roots inventoried here remain reported **CANDIDATE_UNCOMPILED**. S3 has narrower fresh stock compilation of an existing fixture and unchanged `M42FrameCharge`; that does not qualify its new actual-map roots or this follow-up.
5. The local dependency situation has changed: all 1,202 modules of the old generic Pointwise/Quotient import cone are now present in a pinned cache. However, the actual project parents needed for the new endpoint candidate are still absent as objects, including `M48PhysicalIndexTransfer`, `LocalStatement`, `M48SelectedPrefix`, and `ModuleIndex`. No knowingly failing import, candidate compile, cache-writing build, or hosted job was launched for this inventory.

The evidence files alongside this note are `runtime_inventory.json`, `source_authentication.json`, `peer_interfaces.json`, `peer_source_manifest.json`, `served_endpoint_cost.json`, and the exact delivered source snapshots under `peer_source_snapshots/`.

## 2. What the served pair fixes, and what it leaves unspecified

The literal parameter structure in `Zeta23Arithmetic/New/Data/Different.lean` is:

```lean
structure Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
```

`M48ServedObstruction.lean` fixes these parameters with `m48ServedParameters`. Its served-order and served-example declarations retain a binder `(D : Data m48ServedParameters)`. The natural arithmetic certificates about `9239` and `535919` therefore establish properties uniform over admissible data; they do not choose the datum.

### Required admissible fields

`Zeta23Arithmetic/New/Data/AdmissibleData.lean` requires the following information before its dependent constructions become a particular fixture.

| Component | Literal role in `Data` | State at the served pair |
|---|---|---|
| `logX`, `logB`, `logX₁` | Three real scales satisfying the five scale inequalities involving `P.c` | No numerical choice supplied |
| `s`, `m`, `r` | Natural numbers in exponential windows, with `m = 2^(e+1)`, `s = 22(e+1)`, and `r = 3^(e'+1)` | No values supplied |
| `thick` | Finite set of infinite places satisfying congruences and the three-term condition | No enumerated set supplied |
| `g : Fin 2 → ℕ` | Two distinct primes in the required large interval and congruence classes | No values supplied |
| `piG` | Integer of the quadratic field with `piG * star piG = g 0 * g 1` | No coordinate representative supplied |
| `exists_prime_window` | A prime-existence witness for every real window parameter in the indicated interval | No effective certified window implementation supplied |
| Proof fields | Scale, power, congruence, primality, norm, and combinatorial admissibility proofs | No closed fixture instantiates all fields |

Even the auxiliary constant `P.c` uses the chosen bound from `exists_isJetConjugate_generator P`, together with logarithmic/transcendental expressions. It is not a numerical constant evaluated by the served certificate.

The source `New/Data/DataExist.lean` states `exists_data`: for suitable positive `ε`, eventually in `x`, there exists `D : Data P` with specified relations between `x`, `x₁`, and `b`, plus a lower bound for the thick set. Its construction uses eventual thresholds, powers of two and three, existence of primes in progressions/windows, ideal factors, a class-group pigeonhole argument, a principal generator, and a three-term-free construction. It does not export a concrete sufficiently large `x` and all of the corresponding arithmetic objects for `m48ServedParameters`.

An abstract Lean choice from an accepted existence theorem can name an object. That does not turn its classical choices, real parameters, and adelic maps into an executable matrix model. This inspection is not an impossibility or undecidability claim; it identifies what is absent from the delivered computational input.

### Additional data needed for an actual physical quotient calculation

The dependent definitions still need a computable presentation after a `Data` has been fixed:

- `D.E`, its embeddings/infinite and finite places, and integral structures. The field conductor depends on `D.s`.
- The chosen level prime `D.N` and its algebraic integer `D.π`. `New/Seesaw/IndexTypes.lean` defines these using `.choose` from `exists_prime_window` and `exists_pi_mul_star`.
- The level spaces, class representatives and coordinate equivalences. `New/Columns/ColumnDefs.lean` defines `Column` as a level space and chooses a branching matrix with `Classical.indefiniteDescription`. `Filling.Fits.columnCoords` evaluates forms at class representatives and uses a noncomputable Weyl/Bessel equivalence; `Data.columnCoords` adds the chosen central translation.
- The ramified column lattice and actual maps. `Data.integralColumns` is a valuation-ring submodule defined through gauge integrality at every argument. `Data.scaledInclusion` uses `D.seesaw.choose.1`; `projectedPoincare` composes that inclusion, the Poincare map, and the good projector/translate. No finite matrix for this map is given at the pair.
- A fixed positive rational `q` with the required hybrid valuations, the finite translate set `t`, and a concrete finite short column basis. `m48_selected_prefix_sharp` chooses these through existence results and a tagged basis. Its theorem proves a source-level existence statement; it does not serialize the rows.
- The local place `ι`, the full mark `Λ`, and the induced-place map. `IsFullMark` and `inducedPlace` depend on `ι`. The coefficient ring is the actual valuation ring pulled back through the `p`-adic embedding, not an automatically available discrete valuation ring with `p` as a uniformizer.
- The permitted multifold twists and their physical lift maps `D.Θ ϑ`, together with a certified finite comparison model or a structural all-twist theorem. Testing one place and one twist cannot establish the required uniform statement.

These are mathematical and representation requirements, not merely a missing CSV. The absence of the datum and its coordinate model prevents reporting actual values of a shallow-rank function, quotient-layer ranks, Smith factors, or a minimizing determinant at `d = 9239, p = 535919`.

## 3. The retained endpoint certificate is a different available input

The root task identified a useful source-level route that should be kept separate from that computational limitation.

Fix an admissible `D`, a nonsplit served prime, a place, a full mark, and the existing rational normalization. Write

\[
A=\mathrm{integralColumns},\quad
Y=(\prod_{\lambda\in\Lambda}\mathrm{markOperator}_{\lambda})^m,
\quad S=Y(A)+p^{j_p}A.
\]

`Data.IsMarked.hasType_prod_markOperator_pow` in `New/Columns/LocalStatement.lean` gives the literal endpoint

\[
\exists\ell\in\mathbb N,\quad
\ell\le 3\,\mathrm{loss}(p)\,\dim_\mathbb C(\mathrm{Column}),
\qquad \mathrm{IndexDvd}(A,S,p^\ell).
\]

This is not an inference from a scalar average alone. `HasType`, defined in `New/Core/ModuleIndex.lean`, **contains** the `IndexDvd` witness. The latter says that every finite family in the source module admits a square coefficient matrix whose determinant divides the indicated scalar and whose transformed rows lie in the target module.

For `p ∈ D.nonsplitPrimes`, `allowedLoss p = 3 * loss p`. Thus the endpoint exponent bound is already `allowedLoss p * dimColumn`; there is no further factor of three to pay.

The source-level physical transport is:

1. Pull the source certificate back along the ramified-column subtype, using `IndexDvd.comap`.
2. Use `m48_marked_physical_integral` to put the resulting source lattice into the actual physical integrality preimage for each translate and every coprime multifold twist.
3. Apply `IndexDvd.sup` to the finite translate set `t`. Its literal conclusion has determinant divisor `(p^ℓ)^|t|` for any caller family in the span of those images and the target lattice.
4. Use the actual valuation norm to obtain the logarithmic determinant price
   \[
   |t|\,\dim_\mathbb C(\mathrm{Column})\,
   \mathrm{allowedLoss}(p)\log p.
   \]

This covers dependent, repeated, and empty caller families because the generic `IndexDvd` definition and transport lemmas do. The witness exponent `ℓ`, full mark, and coefficient matrix may depend on the place; the displayed **price bound** does not. The follow-up candidate `M48MarkedQuotientIndex.lean` strengthens the target to the intersection of the integrality preimages over all permitted twists, so its matrix can be selected before the twist. This is sufficient for the quantifier order needed by `Data.IndexLe`. It does not assert one natural row-clearing exponent chosen before all places, which is the stronger rowwise interface used by S34+.

At the level prime, the existing Fourier-preimage branch supplies the corresponding `allowedLoss(N)` price. The other primes use the existing zero/unit-index branches. The retained sum estimate

\[
\sum_{p\in U}\mathrm{allowedLoss}(p)\log p\le\mathrm{budget}
\]

already includes the level and the factor of three in the nonsplit charges. Multiplication by `|t|·dimColumn`, followed by the selected prefix's count bound, gives

\[
\delta\le |t|\dim(\mathrm{Column})\,\mathrm{budget}
\le 5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget}.
\]

### Dependency and scope limit

The retained source chain is explicit:

`IsMarked.hasType_prod_markOperator_pow`
→ `IsMarked.hasType_markOperator`
→ `Columns.hasType_markOperator`
→ `TwistingData.hasType_twisted_hecke`.

The last theorem uses the actual `hY` intertwining, the two factorization sides, and the arithmetic depth/excess estimates. All of these files retain Alpöge / Claude / Anthropic attribution and upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` under Apache-2.0.

The existing `hybrid_short_index` already obtains the broad index conclusion through `exists_indexDvd_Bmu_divisible`. Avoiding those two final declaration names exposes a useful intermediate dependency cut, but does not remove the retained Hecke-type input. The strict independent B051/B052 supplier remains open. A successful future compilation would validate this retained-input composition at its stated origin policy; it would not, by itself, discharge that independent supplier role.

Nor does this determinant certificate identify the tested pivot sum `Σ min(v_j,h_p)` or an actual invariant-factor/layer profile. Non-diagonal matrices can mix rows and exploit source-module relations in ways that rowwise clearing charges do not record. No quotient-pivot mass equality or physical-rank substitution is inferred here.

## 4. Served-prime endpoint price: a parameter calculation

Let `L = D.logB`. In the literal current source, `IsServed` is a conjunction and its `¬IsShortPrime` component is `hserved.2.1`; there is no separately declared `IsServed.notShort` accessor at the inspected head.

For the served prime, `loss p = f L²(a/p)`, `budget = f a L³`, and `allowedLoss p = 3 loss p`. Consequently

\[
\mathrm{allowedLoss}(535919)\log(535919)
=\frac{3\log(535919)}{535919\,L}\;\mathrm{budget}.
\]

At the retained lower bound `L ≥ 64`, the coefficient is at most

\[
\frac{3\log(535919)}{535919\cdot64}
\approx 0.00000115383618279099778377247072729878597475855689307122
<1.154\times10^{-6}.
\]

`served_endpoint_cost.json` records an 80-digit Python `Decimal` calculation. This is a parameter diagnostic for the retained certificate's upper price, multiplied by `|t|·dimColumn` in the physical family bound. It is not a formal Lean numerical comparison, a computed determinant, or an observed depth profile of a concrete admissible datum. No primality checks or prior scalar full-row obstruction were repeated.

The exact existing source occurrence of the lower bound is the line `have hL : 64 ≤ D.logB := D.le_of_hasLogBound` in `m48_served_scalar_collision_over_budget_pow_forty_one`, `Continuation/M48ServedObstruction.lean`. Its common source mechanism is `New/Data/Magnitudes.lean`: the instance `HasLogBound D u D.logB D.logB.log`, the default exponent comparison proved from `D.scale`, and the protected lemma `Data.le_of_hasLogBound`. These are source references for the parameter bound; no new compilation of that application is claimed. `source_authentication.json` includes both files at the inspected head.

## 5. Peer interfaces and their exact status

The 15 Lean snapshots were extracted with `git show` at their exact delivered commits. The manifest records source path, byte count, SHA-256, Git blob, and whether a fixture was frozen before the candidate or serialized retrospectively. The 20 theorem signatures in `peer_interfaces.json` are source text, with enclosing variables and namespace still applicable; they are not elaborated types.

| Lane | Delivered source identity | New roots | Supported qualification status |
|---|---|---:|---|
| S3 | Head `1c8600954b9caafc8dd8864cf4609f6249a87ad5`; tree `21e82e54edf36c370c38b15149c550524324f765`; fixture freeze `e7d644a733554b784d97940821125b3f6a0f6efb` | 3 | All new actual-map roots candidate/uncompiled |
| S4 | Published head `c43b7e9c418659d820be0f735a0bbabd0981698d`; local history `9f3451e5a729c85b3550183ef269ab6a4d1befab`; same tree `dccf2bce4b8d4e50c1f1629c0ed4b20cd79be422` | 9 | All new roots candidate/uncompiled |
| S34+ | Head `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a`; tree `968cd04df37083389eb6a6886393529695a7432d` | 8 | All new roots candidate/uncompiled |

The S3 local checkout had subsequently advanced to `bdb69528d24bf5cb33fa80911ad9d5474b5c0c24`. Its inspected candidate and literal fixture bytes were independently compared with `git show 1c860095...` and were identical. No later-head qualification is inferred.

### S3: rank of the actual projected map

The new source proposes, for every admissible datum and every translate,

\[
\left(1-\frac{5001}{1000b^4}\right)\dim_\mathbb C(\mathrm{Column})
\le\dim_\mathbb C\operatorname{range}(\mathrm{projectedPoincare}_s),
\]

then positive rank and nonzero map. The exact roots are `m47_actual_projected_rank_lower_candidate`, `m47_actual_projected_rank_pos_candidate`, and `m47_actual_projected_ne_zero_candidate`. This is a complex-linear image-rank statement. It supplies neither a quotient-class independence theorem nor a shallow-depth rank estimate on one selected short family.

The handback reports fresh stock compilation of `R2Expected.F005` and unchanged `M42FrameCharge`, with exit zero. The next unchanged `M47FrameRank` process was killed with signal 9 after about 87.5 seconds and an empty log. A bounded retry timed out at the fixture before reaching M47. Exact/binder/universe/axiom comparison, real closure exports, fresh-kernel/repeat, independent rebuild, and alternate-kernel gates were not completed. No such result transfers to the new three roots or to the current source head.

### S4: translate-invariant source preimages

The four physical source roots propose equality of the actual scaled kernels and of the physical integrality preimages across translates; one least marked-source depth working for every translate and permitted twist at a fixed place/mark; and filtration inclusion for the actual joint sum map. The sum-map kernel retains cross-translate cancellation. This does not identify all translate image modules, eliminate the combined image price, or give all-place uniform natural depths.

The other five inventoried roots concern common rational-scale credit and served-prime rescaling. Their source and literal fixture are preserved, but no new normalization affordability or original-unit qualification is reported. The retained endpoint route in Section 3 can consume source integrality directly without claiming that the S4 place-dependent depths are already all-place charges.

### S34+: one-family cost/rank receiver

The precise proposed Lean receiver is `selected_two_tier_exact_short`. It fixes the same `q` and `t`, a finite actual short row pool `E`, a shallow subset `F ⊆ E`, and natural exponents `e : ℕ → D.rows → ℕ` satisfying the actual integrality test at **every** place and allowed twist before those local choices are made. Let

\[
R=\dim\operatorname{span}(E),\quad r=\dim\operatorname{span}(F),\quad
L_N=|t|\dim(\mathrm{Column})\,\mathrm{allowedLoss}(N)\log N.
\]

When row costs in `F` are at most `τ`, row costs in `E` are at most `H`, and

\[
L_N+r\tau+(R-r)H\le
5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget},
\]

the candidate constructs one full-rank basis inside the actual short pool, preserves its norm/covolume bound, and reaches `ExactShort` through the selected-index receiver. No actual `r,τ,H` meeting this cap is supplied by the handback.

The separate paper handback gives a stronger rank-truncated multilevel formula. For a finite row pool with all-place weights `c(z)`, sorted cost thresholds `0=λ₀<⋯<λ_m`, and `R_j = dim span{z:c(z)≤λ_j}`, the minimum total cost among independent `n`-row subsets is

\[
\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)(n-R_j)_+.
\]

Using `n₀ = ceil((1-4/b²)rowDim)`, the corresponding sufficient selected cap is `L_N` plus this sum at `n₀`. This multilevel theorem is paper-only; the supplied Lean candidates cover the full-rank two-tier statement. The criterion optimizes a fixed finite row pool under its diagonal rowwise scheme, not arbitrary non-diagonal `IndexLe` certificates. That is why the retained endpoint transport in Section 3 can be affordable without calculating these particular rowwise costs.

The S34+ generic fixture attempt stopped at missing `Mathlib/Data/Complex/Basic.olean`; its scalar baseline fixture was killed before the candidate. The three `Closed*Expected` files in its snapshot are explicitly retrospective serializations, not independent pre-body freezes. All exact comparison and transitive qualification gates remain uncompleted.

## 6. Read-only qualification feasibility

The runtime inventory records a fresh `lean --version` response identifying Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The prior full archive-authentication receipt remains historical evidence and is not relabelled as a new candidate check.

The new read-only cache root `/tmp/pr333-r3-gwin-mathlib` has Mathlib HEAD `56a005855ea17e0b0958f73ec801ae140b0a1679`; all eight package revision identities match its manifest. Its seven package object roots plus Mathlib supply the entire prior 1,202-module generic cone. In particular, the former first missing dependency `Mathlib.Data.Nat.Pairing` now exists with a Lean-4.35.0 object header. This is a real change in dependency availability. Existing objects are cache inputs, not fresh compilation of this project's source.

The same bounded inventory found no object path for any of the following actual parents anywhere under `/workspace/scratch` or `/tmp`:

- `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer`
- `Zeta23Arithmetic.New.Columns.LocalStatement`
- `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix`
- `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization`
- `Zeta23Arithmetic.New.Core.ModuleIndex`
- `Zeta23Arithmetic.New.Endgame.ShortAndEnough`

Thus a fixture for the actual endpoint cannot import its project prerequisites in the observed environment. Building that transitive project cone would be a different and substantially larger action. The prior authenticated compact preparation also stopped at missing historical blob `6f6e94f609b11dbe508bbcbc0c6231bebb87e674`; a read-only `GIT_NO_LAZY_FETCH=1 git cat-file -t` still found it absent. The recovered `2162f2c4...` blob is present. No source-stage gate was bypassed.

At inventory time `/workspace` had roughly 58 MB free and `/tmp` roughly 1.33 GB free; these are transient observations on a shared environment, not declared requirements. No large cache was downloaded or duplicated, no other worker directory was modified, and no broad dependency build was started. The root task explicitly prioritized the new actual endpoint over recompiling unrelated old generic helpers, so no such optional retry was made.

A final read-only recheck at `2026-12-10T02:02:22Z`, with source HEAD at fixture freeze `2e26ddff801870ba36966f375a496456e6d1a59f`, still found none of the six parent objects, nor either new `M48MarkedQuotientIndex` / `M48SelectedMarkedQuotient` object. Free space was then 31,174,656 bytes on `/workspace` and 905,785,344 bytes on `/tmp`. The follow-up's seven proposed roots therefore remain **CANDIDATE_UNCOMPILED**, with import/fixture compilation, exact-type/binder/universe checks, axiom checks, declaration closure, fresh kernel, repeat, independent dependency rebuild, and alternate kernel **NOT_RUN** by this inventory. The blocker precedes the actual import; there is no candidate compiler error and no theorem rejection to report.

## 7. Disposition

The concrete mathematical result of this inspection is the separation of two meaningful next inputs: a retained full endpoint determinant certificate that can be transported with an affordable uniform price, and an independent physical-depth/rank supplier that is still absent. The source supports the first as a composition to implement and qualify under retained attribution. It does not provide a materialized served `Data` on which an actual depth profile has been measured, nor a newly qualified proof of either interface.

`proof_acceptance=false`; `independent_supplier_admitted=false`. Original frozen units and `RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` retain their existing dispositions.
