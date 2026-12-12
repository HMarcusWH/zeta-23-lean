# S1-N2 — population refinements and exact open supplier

**9 December 2026. Partial mathematical handback; no independent supplier or RH admission.**

This review adds four Lean modules with 25 supporting theorem bodies, separately authored expected propositions for every added theorem, and a scoped stock/type/axiom driver. It does not prove S1.09 or the selected-prime supplier. The original 15-unit S1 denominator and 186-unit project registry are unchanged.

**New formal status:** All 25 additions remain uncompiled source candidates. The final narrow Mathlib-only diagnostic exited at import loading because the pinned InfiniteSum.Real.olean was missing; it did not reach theorem checking. No new stock, exact-type, axiom, closure or alternate-kernel acceptance is claimed.

The all-exponent, null-sequence and selected terminal declarations already exist on the baseline, but their values use the retained M48 hybrid arithmetic chain. Their names do not establish an independent dependency cut.

## 1. Exact baseline and scope

| Object | Identity |
|---|---|
| PR and assignment baseline | 35de178dbbca5700ec884f368ec7849075a296fe |
| Baseline tree | d5de256b4896caeb40e51479943992fd6701e4c7 |
| Sealed arithmetic parent | 21d8cd42b40cfd8dfb4e290b28860cb4615c7ca8 |
| Main/publication parent | f6471f0e2027e2aaaca1315e0768826ee01e5840 |
| New expected-type source freeze | 69fe5e53c562881436290e76b350aaaac4eb74c7 |
| Compact compiler | Lean 4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc |
| Compact Mathlib | 56a005855ea17e0b0958f73ec801ae140b0a1679 |
| Host epoch, not replayed here | Lean 4.33.0-rc2; Mathlib 51e6992efd06126df61a496bebf8f49482a4e129 |

The new files are additive. No existing theorem, frozen type, source seal, registry, claim flag, held lane, or workflow is edited. This is an isolated review delta; integration still needs the ordinary composition review. No merge or shared-branch update is part of this handback.

The three definition-only expected files precede the candidate implementation commit. They were written separately from the corresponding candidate bodies. The snapshot fixture reconstructs the original Good predicate, logarithmic weight and finite prime cutoff directly; it does not use a candidate-defined expected right-hand side. Source freezing is not elaborated-type acceptance.

## 2. New mathematical work

### 2.1 A finite-snapshot criterion that retains fixed primes

Fix an exponent κ, and for each allowed prime d fix a positive real amplitude A_d. Choose natural cutoffs X_n tending to infinity and real horizons Y_n tending to infinity. The schedules need not be monotone.

Using the actual complete-window positive-part energy E_d, define the finite set

    B_n = {d prime : d ≤ X_n, AllowedPrime d, A_d · Y_n^κ < E_d(Y_n)}.

The new sufficient analytic premise is a bound K that is uniform in n:

    for every n, sum_{d in B_n} log(d)/d ≤ K.                 (SnapshotMass)

The candidate proves:

    SnapshotMass
      → Summable (MassWeight {d : AllowedPrime d ∧ ¬ Good κ d})
      → MassInf {d : Good κ d}
      → CountRich {d : Good κ d}.

It then uses the existing finite-height twist-density selection to obtain, for every b > 1/2 and T ≥ 0,

    ∃ d, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d.

**SnapshotMass remains unproved for the actual energy at exponents tending to zero.** This is an explicit sufficient interface, not an equivalence with Good or CountRich and not an unconditional population result.

Why the deduction is valid:

1. Fix an allowed nongood prime d. The negation of the exact Good definition says that, for every fixed C > 0, eventually E_d(Y) > C·Y^κ.
2. Apply this with the already fixed A_d. Since Y_n tends to infinity, the strict energy inequality eventually holds along the observations.
3. Since X_n tends to infinity, d eventually lies below the prime cutoff. Thus each nongood prime eventually stays in every later bad snapshot.
4. For a finite set of nongood primes, synchronize only those finitely many thresholds. Its nonnegative total weight is bounded by one sufficiently late snapshot, hence by K.
5. The bound on every finite subsum gives summability. The retained divergence theorem for the actual allowed prime progression leaves divergent good-prime mass.

No prime is selected after the observation horizon. No uniform threshold across all primes is assumed. The proof does not interchange an infinite sum and a limit.

The Mathlib-only core is:

    Zeta23.Step4Compression.Common.summable_indicator_of_bounded_persistent_snapshots

The actual-energy roots, in Zeta23.Step4Compression.Weighted.S1, are:

- mem_finitePrimeLabels
- mem_energyBadSnapshot
- eventually_energy_gt_of_not_good
- summable_not_good_of_bounded_energy_snapshots
- massInf_good_of_summable_not_good
- countRich_good_of_bounded_energy_snapshots
- selected_good_of_bounded_energy_snapshots

The arithmetic bridge retains m26_allowed_massInf, massInf_implies_countRich and countRich_twist_selection. Their provenance and proof costs remain visible; a fresh transitive audit of the new compositions is still required.

### 2.2 All exponents and one positive null sequence are equivalent

Good is monotone in the energy exponent because every witness has Y ≥ 2. Increasing κ retains the same d, the same positive constant and the same complete-window witnesses.

For a requested η > 0, convergence κ_i → 0 supplies an index with κ_i < η. The entire count-rich population at κ_i is then a subset of the good population at η. Conversely, an all-exponent supplier applies to κ_i = 1/(i+1).

The resulting equivalence is direct:

    countRich_good_supplier_target
      ↔ countRich_good_supplier_null_sequence_target.

It does not pass through RH, a terminal, or a previously closed arithmetic supplier. Both sides still need an actual supplier proof.

SupplierReductions contains 11 roots:

- countRich_mono_of_subset
- Good.mono
- GeneralGood.mono
- countRich_good_mono
- countRich_good_supplier_of_null_sequence
- countRich_good_supplier_null_sequence_of_all_exponents
- countRich_good_supplier_iff_null_sequence
- exists_good_prime_twistsAvoid
- selected_prime_cofinal_supplier_of_countRich_good_supplier
- selected_prime_cofinal_supplier_of_countRich_null_sequence
- selected_prime_cofinal_above_of_countRich_good_above

The last theorem keeps a restricted lower endpoint κ₀ explicit. Applying it at 9/8 cannot be mistaken for a full-range supplier.

### 2.3 Twist avoidance preserves a whole count-rich population

For the exact counting definitions,

    CountRich G ↔ ¬ PowerSavingCount G.

The failure of the cofinal counting lower bounds supplies a power-saving upper with coefficient one after a sufficiently late cutoff. Finite unions of power-saving populations remain power-saving, with the smaller positive saving.

Consequently,

    CountRich G ∧ PowerSavingCount B → CountRich (G \ B).

Applying this to the actual Bad(b,T) gives

    CountRich {d : Good κ d}
      → CountRich {d : Good κ d ∧ TwistsAvoid d b T}

for b > 1/2 and T ≥ 0. This preserves a whole rich population, strengthening the existence-only selection interface. It makes no claim that CountRich implies MassInf.

PopulationPersistence contains six roots:

- powerSavingCount_of_not_countRich
- countRich_iff_not_powerSavingCount
- primeCountBelow_union_le
- powerSavingCount_union
- countRich_sdiff_of_powerSavingCount
- countRich_good_twistsAvoid

## 3. Exact remaining mathematical input

One sufficient missing theorem is: choose a positive sequence s_i tending to zero and prove, for every i,

    CountRich {d :
      AllowedPrime d ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ x in atTop, primeError (d : ℕ) 18480 x ≤ C * x^(s_i - 1/2)}.

The prime is fixed before its constant and eventual threshold. The existing population_of_countRich_fixedPrime_error then produces the four population/selection targets, with the required exponent slack.

Alternatively, establish SnapshotMass for a positive null sequence of energy exponents. Each exponent may have its own amplitude family, cutoff schedules and finite bound. The new proof does not establish these bounds.

The matching-order alternative does not cheaply pay this input. The existing PrimeErrorResiduePopulation argument shows that an actual untwisted off-line zero forces a power-saving count of primes with matching twisted orders at that zero. Rich matching populations approaching 1/2 would themselves force right-half-plane nonvanishing, including the principal-character case.

## 4. Restricted endpoint and failed shortcuts

With the actual normalization,

    E_d(Y) = integral from Y to Y^(3/2) of [R_d(x)]_+^2 dx.

If |R_d(x)| ≤ K_d·x^(θ−1), θ > 1/2, on a sufficiently late complete window, then

    E_d(Y) ≤ K_d²/(2θ−1) ·
             [Y^(3θ−3/2) − Y^(2θ−1)]
           ≤ K_d²/(2θ−1) · Y^(3θ−3/2).

| Boundary | Error decay | S1 energy exponent | Positive amplitude |
|---|---|---|---|
| Closed θ = 7/8 | x^(−1/8) | κ ≥ 9/8 | (4/3)K_d² |
| Earlier θ = 43/48 | x^(−5/48) | κ ≥ 19/16 | (24/19)K_d² |

The Family 003 premise remains retained pending its replay and the actual contour compositions. This handback does not establish a fresh restricted-endpoint kernel receipt.

The closed energy endpoint is compatible with a fixed multiplicative constant. The coefficient-one S2 pointwise endpoint still requires β > 7/8: a positive exponent gap absorbs K_d; equality does not.

Changing generalized moment p or window power L does not improve the strip for free. The same input gives energy exponent pL(θ−1/2), and S1.08 divides by pL, recovering θ−1/2.

A favorable signed point cannot supply positive energy control. The generic polar counterexample with an oscillating cosine has arbitrarily late favorable signed points while its positive energy grows at a positive power. That is a counterexample to the proposed abstract implication, not a counterexample to the actual arithmetic estimate.

## 5. Original 15-unit disposition

Every original unit still lacks a new-head complete qualification receipt in the inspected snapshot. Historical module compilation and historical reachability are separated below.

| Frozen unit | Actual source / fixture | Disposition |
|---|---|---|
| S1.01 | BadDensity / WeightedSuccessor.S101 | Support body present; reachable in historical accepted population graph; fresh qualification pending |
| S1.02 | MassCounting / WeightedSuccessor.S102 | Support body present; historical reachability; fresh qualification pending |
| S1.03 | PopulationCounting / Generic.S103Select | Support body present; historical reachability; fresh generic-epoch qualification pending |
| S1.04 | BadDensity / WeightedSuccessor.S104 | Conditional selection body; historical reachability; fresh qualification pending |
| S1.05 | SelectedPrimeConfinement / WeightedSuccessor.S105 | Conditional confinement; historical module log, not a root in the archived four-population graph |
| S1.06 | SelectedPrimeConfinement / WeightedSuccessor.S106 | Conditional RH receiver; fresh exact/type/closure/alternate receipts pending |
| S1.07 | SelectedPrimeConfinement / WeightedSuccessor.S107 | Conditional null-sequence receiver; fresh receipts pending |
| S1.08 | SelectedPrimeConfinement / WeightedSuccessor.S108 | Conditional generalized receiver; fresh receipts pending |
| S1.09::all-exponents | IndependentSupplier | Existing body uses M48 hybrid input; independent supplier OPEN |
| S1.09::null-sequence | IndependentSupplier | Existing body derives from hybrid all-exponent supplier; independent supplier OPEN |
| S1.10::all-exponents | Terminal | Existing hybrid terminal body; independent terminal BLOCKED |
| S1.10::null-sequence | Terminal | Existing hybrid terminal body; independent terminal BLOCKED |
| I333.S1.SELECTED.TARGET | IndependentSupplier | Existing hybrid-derived body; independent selected supplier OPEN |
| I333.S1.SELECTED.C | ConditionalClosure / Weighted.S1SelectedC | Conditional receiver present; fresh complete qualification pending |
| I333.S1.SELECTED.T | Terminal | Existing hybrid terminal body; independent terminal BLOCKED |

Denominator: 3 support proofs, 6 conditional proofs, 3 independent supplier roles and 3 terminal roles. The 25 added support roots do not change this denominator.

The baseline source has:

    countRich_good_supplier :=
      m26_good_supplier_of_tolerance fixed_prime_tolerance_via_m48_hybrid

The hybrid tolerance uses m50_tagged_supply_of_m48_hybrid and m51_schedule_candidate. Retained marked-prime and level-prime arithmetic remains credited to Alpöge / Claude / Anthropic, original upstream lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. Renaming or wrapping that chain would not make it independent.

## 6. Verification performed and exact historical evidence

### This session

- Baseline python3 -B verification/step4-pr333/test_assembly.py: 6 tests, PASS.
- Baseline python3 -O -B verification/step4-pr333/test_assembly.py: 6 tests, PASS.
- Official Lean archive SHA-256 matched the release metadata: 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d.
- Existing Lean executable reported the exact required 4.35.0 compiler commit.
- Candidate and fixture Git blobs were fetched back and compared with submitted text.
- On candidate commit 0fdd58e608c409056f2a151b0540e398e7cfb85a, both assembly source-test invocations were repeated: 6 tests PASS in normal mode and 6 PASS with Python optimization. These are source diagnostics, not Lean proof acceptance.
- The supplied qualify.py passed Python syntax parsing. The 25-root driver itself was not executed.
- Full authenticated stage preparation was not completed. The executor disconnected, and subsequent dependency setup was limited by available disk space. One dependency-materialization process received SIGKILL; its cause was not independently established.
- The final direct generic diagnostic used Lean 4.35.0 at the pinned Mathlib source and exited 1 at import loading: Mathlib.Topology.Algebra.InfiniteSum.Real.olean was missing. No candidate .olean was produced and no theorem body or exact-type challenge was checked.
- The complete command, search path, failure, source identities and earlier setup results are recorded in [generic-verification.json](generic-verification.json); the exact final compiler output is [generic-compile.log](generic-compile.log).
- The local diagnostic narrowed the generic import and added one terminal newline. Its expected-source copy also had one extra terminal newline. Both byte differences were independently checked against the immutable repository blobs and are recorded explicitly; neither copy is reported as an exact-byte replay of the saved repository source.
- The full new 25-root stock replay, four-channel closure, independent repeat, alternate-kernel replay and scientific admission are not established by this handback.

### Current baseline jobs, observed at 15:46:38 Stockholm

| Check | Evidence | Disposition |
|---|---|---|
| Source composition | [run 48322792001 / job 148369593866](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/job/148369593866) | PASS_SOURCE_SCOPE_ONLY |
| Four shared populations | [run 48322795205 / job 148369607263](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795205/job/148369607263) | Queued |
| Weighted paper assembly | [run 48322794842 / job 148369606047](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842/job/148369606047) | Queued |
| Prime paper analysis | [run 48322794842 / job 148369606151](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842/job/148369606151) | Queued |
| Family 003 | [run 48322794842 / job 148369606307](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842/job/148369606307) | Queued |
| Full contract replay, source job | [run 48322795036 / job 148369646044](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795036/job/148369646044) | Queued |

The current source ZIP [16295860370](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/artifacts/16295860370) was independently rehashed as c0cc774c6e9521e79284e10a71571c7800d29a63270b2e9f4f282baca1a9ffb4. Its source receipt hash is aaa62af2caafff4176b821265d02e252215ad55d2b99d80c33391deb7397dd7a. The receipt expressly says proof_acceptance=false, current_compiler_accepted=false and canonical_admission=false.

### Historical four-population acceptance, independently authenticated

[Run 48212138590 / job 147990779049](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48212138590/job/147990779049) belongs to head 133b6a8c2061fe15b7496606ef7b578f1b8ed987, tree 36d8c35de7c0b41138ca1deeab6faefcb8d3f59a. It is not a new-head receipt.

The actual [archive 16281912540](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48212138590/artifacts/16281912540) matches SHA-256 98a61b24236a14a0bb5eaf5eec0b7b8a3321213c5b0fadec7ac6aada6ba3ff8c. The decompressed graph was independently recounted.

| Root | Reachable declarations |
|---|---:|
| twistAvoid_massInf | 73,585 |
| selected_cofinal_of_selected_pointwise | 55,727 |
| population_of_countRich_fixedPrime_error | 68,089 |
| population_of_summable_fixedPrime_exceptions | 73,635 |

Union: 73,636 declarations; 962,820 type edges, 1,720,239 value edges, 6,558 structural edges and 877,015 instance edges; total 3,566,632. The recount found zero unresolved references and only propext, Classical.choice and Quot.sound. Archived exact-type markers and Nanoda/default-kernel acceptance were inspected. Those kernels were not rerun by this recount.

| Component | SHA-256 |
|---|---|
| Decompressed graph | 620009599cf0130ba1d9eae20083cec144d4597a96deec08c692e64cfa7a50df |
| Stock receipt | 71761c3926bd9b11b23f3e1fa188732fde92003d28f9e0c89f94c88606cf66c7 |
| Closure receipt | f1cb4b66f81deb66ccd7033a716380180df7ea97586fd4b0fcdfad1de5c6e205 |
| Alternate receipt | 2150b88bcb10be60a2c0dd8760cf90eec9725ec5bcad4326526ca5d03fb92960 |
| Comparator log | 5b304adfe00c8107856812ee5184f11fcb2582fe7931ce1f2038375a4cce8171 |

Raw proof exports and original compiled objects are absent from this archive; their recorded hashes were not independently recomputed.

## 7. Concrete compiler and integration dependencies

These are actual historical failures on 9460baa877d3bd004133849709658c44b5c07c50. The two project-source blobs are unchanged on the inspected baseline. They are relevant blockers, not a claim that the current queued jobs have already failed.

1. **Weighted assembly:** [job 148094515609](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48243021148/job/148094515609), CountByIntegralChi.lean at lines 65 and 168. The logDeriv_mul rewrite expects function multiplication while the goal has an explicitly written pointwise lambda. Blob 924cc5c863b9429d18c53faf2ddb99bf66010592.
2. **Shared principal-character API:** [job 148094515552](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48243021148/job/148094515552), CharacterRampLine.lean at line 40. An explicit natural modulus is supplied where LFunctionTrivChar_eq_mul_riemannZeta expects a non-equality proposition. Blob 4b484e96121b59113170ecb83ef5e617c1ba1eac.
3. **Family 003 external dependency:** [job 148094515663](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48243021148/job/148094515663), RellichKondrachov/MeasureTheory/Function/LpSpace/Restrict.lean at line 49 and later. memLp_indicator_iff_restrict expects NullMeasurableSet; subsequent extendByZeroFun applications have changed argument positions. [Archive 16290548682](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48243021148/artifacts/16290548682) matches d5fe1d5c8c9bf2e284900771bea2bdaa098a1bcfa0d46ffff0928ed1310339ab.

The Family 003 dependency adaptation belongs to GWIN; M50 parser repair belongs to S34+.S. No shared analytic or external package file is edited in this S1 patch. S2 can use the population-persistence/selected-prime results after qualification; their current proof/receiver boundaries remain explicit.

The assignment's lane-wrapper, shared-worker and expected/s1-n2/ExpectedTypes paths do not exist on the baseline. Actual fixtures are GenericExpected, WeightedSuccessorExpected, WeightedExpected and FixedPrimePopulationExpected; actual workflows are step4-pr333-shared, step4-pr333-paper and step4-pr333-orchestrate. The new successor directory does not replace those historical fixtures.

## 8. Assumption counterchecks

These are exact mathematical countermodels on synthetic labels or synthetic energy, not executed tests of prime error.

| Removed assumption | Countermodel |
|---|---|
| Uniform K | Unit weights and snapshots {0,…,n}: every label persists, but mass diverges |
| Eventual persistence, weakened to infinitely often | Singleton snapshots {v₂(n+1)}: mass one at each observation, every label recurs, total label mass diverges |
| Nonnegative weights | Alternating ±1 weights on even-length initial segments: zero snapshot sums but no summable family |
| X_n tending to infinity | Nongood primes above a bounded cutoff remain unseen |
| Y_n tending to infinity | Synthetic energy vanishes at the observed horizon but grows later |
| A_d fixed before n | Moving amplitudes A_(d,n)=Y_n² can hide synthetic growth E_d(Y_n)=Y_n^(κ+1) |

The implemented statement retains all six conditions. Finite numerical samples cannot certify SnapshotMass.

## 9. Scoped reproduction and disposition

The supplied qualify.py is a provisional stock/type/axiom driver, not a full acceptance gate. On a clean checkout of this isolated review commit, prepare a fresh compact stage with the unchanged project script, then run:

    bash verification/step4-pr333/qualify_s3_direct.sh prepare "$S1_STAGE" "$S1_RECEIPTS"
    python3 -B verification/step4-pr333/s1-n2-successor/qualify.py "$S1_STAGE" "$S1_RECEIPTS"

Use separate absolute S1_STAGE and S1_RECEIPTS paths, with no inherited project objects. The driver binds the stage to its current source head, copies the three fixture files from the independently frozen commit, applies the existing rigid-universe challenge to 25 roots, and checks their axiom reports. Logs and receipts are written outside the source stage. It never writes a proof_acceptance=true or admission receipt.

After any stock success, full type/value/structural/instance closure, required exclusions and provenance, an independent repeat, alternate kernel and scientific review remain separate work. The original support release denominator and manual claim flags remain unchanged.

**First remaining mathematics:** an actual fixed-prime rate on count-rich populations approaching the critical-line tolerance, or an independently proved snapshot-mass bound strong enough to supply it. The additions in this patch provide deductions with explicit premises; they do not supply that analytic estimate.
