# Native Lean build and admission specification

## 0. Status and non-negotiable boundary

This is the implementation specification accompanying `README.md`. It is not a PR, a new compilation receipt, or an instruction to mark RH proved. The files listed under `verification/WORK_PACKAGES.json` are proposed local modules and theorem roots. The proof of the complete result is not yet a Lean artifact. Implement actual proofs of the named low-level claims and only then compose the terminal. The decisive tensor mathematics is explicitly attributed to the four pinned papers; native formalization is not independent mathematical discovery.

## 1. Start from the exact repository and preserve history

Current inspected PR340 (`da429f767bc4bad8d815f7aed2b85982ad15f237`) contains the relevant native Step4 roots and the paper bridge. PR333 (`3dc1cc3f0bceb11f34ac222ca4088a6de350395b`) is a separate current head; the merge base is `600018f35a5da7b1c6d51570ea089be75bc88ec0`. PR340 is 12 ahead, 2 behind this comparison. Both were draft/open. Do not treat either as already merged or qualified. These refs are from the read-only inspection, not authorization to overwrite remote history.

Example setup for an isolated local branch, after checking the refs and following the repository source-policy rules:

```bash
git fetch origin research/step4-closure-routes-20261201 research/step4-local-paths-20261212
git worktree add --detach ../zeta23-native-r8 da429f767bc4bad8d815f7aed2b85982ad15f237
cd ../zeta23-native-r8
git switch -c research/step4-native-r8-tensor-closure
# Review the two PR333 successor commits and their source-seal policies first.
git log --oneline 600018f35a5da7b1c6d51570ea089be75bc88ec0..3dc1cc3f0bceb11f34ac222ca4088a6de350395b
git diff --stat 600018f35a5da7b1c6d51570ea089be75bc88ec0 3dc1cc3f0bceb11f34ac222ca4088a6de350395b
# Integrate the reviewed successor only on this private branch with the
# required new source seals and exact delta tests. Never rewrite a shared PR.
cat lean-toolchain
git status --short
```

The host project inspected at PR340 uses Lean 4.33.0-rc2 and Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`. Preserve the exact `lake-manifest.json` and all toolchain pins. The current native checker forbids `Zeta23Arithmetic` origins; use the host `Zeta23/` project for this reconstruction. Do not add a dependency on an incompatible arithmetic object epoch or weaken the origin gate. If truly necessary, port a precisely attributed *source* lemma to the host and verify it independently rather than trusting its old `.olean`.

Do not use `lake update`, inherited unverified `LEAN_PATH`, shared cache resets, synthetic substitute physical objects, or global changes to make a local proof elaborate. Inspect all generated source policies before modifying them; add a separate research scope with an explicit inventory rather than editing old fixture expectations or denominators.

## 2. Layout: three independent native subpackages and one terminal

All paths below are proposed new modules under the inspected existing `Zeta23/Step4Compression/Native/` root. Keep the new work outside the existing terminal import closure until admitted.

```text
Zeta23/Step4Compression/Native/
  ExactPrefixEnergy/             # A01–A18, unconditional support
    Source.lean
    ParitySums.lean
    Repair.lean
    Residual.lean
    StepIntegral.lean
    Mellin.lean
    Plancherel.lean
    ZeroDetector.lean
    ReciprocalZeta.lean
    SharpPerron.lean
    RepairedDirichlet.lean
    EnergyRate.lean
    PeriodCovariance.lean
    JordanCofactors.lean
    SquarefreeCounts.lean
    GramBounds.lean
    CompressionRate.lean
  ThetaPrimeBands/               # P00–P10, no tensor dependencies
    Kernel.lean
    ZeroTrace.lean
    DensityDivision.lean
    FixedZeroWitness.lean
    ExplicitFormula.lean
    PrimeWeights.lean
    RationalMesh.lean
    EndpointSeparation.lean
    CommonDilation.lean
    RegularData.lean             # P00: definitions only
    PrimeExcess.lean             # P10: proof, not imported by lower branch
  TensorComparison/              # T01–T36, attributed reconstruction
    Geometry/                    # algebra, prices, closure, curvature, routing
    Modular/                     # two-error comparison, boundary flux, plane
    Adelic/                      # blocked comparison, height, envelope, common H/J
    Pressure/                    # finite reads, Bose/masks, local tags, activation
    Digits/                      # reflection, low/high filtered digits, assembly
    Admissibility.lean
    ArithmeticUpper.lean
    GeometricLower.lean
  R8Closure/
    NoDisplacedZero.lean
    EnergyConsequences.lean
    Terminal.lean
research/step4-native-r8-20261214/
  README.md
  proofs/
  sources/                       # provenance, references, hashes; no vendored PDFs required in Git
verification/step4-native-r8/
  INPUTS.json
  CONTRACTS.json                  # new scope, not an edit to historic registries
  EXPECTED/                       # independently authored exact expected theorem types
  scope.py
  qualify.py
  test_scope.py
  SOURCE_POLICY.json
.github/workflows/step4-native-r8.yml
```

A single work-package record may require multiple small `.lean` modules. Conversely a stable shared module may contain several theorem roots. The machine registry is a dependency map, not a requirement to have exactly one Lean file per theorem or to add all proposed paths before proofs exist. Put large tensor foundations behind thin explicit APIs so the exact-source analytic results remain usable without importing the very heavy proof cone. Keep the terminal physically separate from all experimental or conditional roots.

### Reuse existing source, not similar names

| Existing inspected module | Actual relevant declarations / role | What must still be built |
|---|---|---|
| `Zeta23/OPICATerminal/DisplacementCore.lean` | `displacement`, `displacement_nonneg`, `displacement_le_half`, `displacement_bound`, `exists_right_zero_of_lt_displacement` | Use actual nontrivial zero carrier; no independent zero-set definition. |
| `Zeta23/Step4Compression/Common/Displacement.lean` | `displacement_zero_iff_stock_rh` | Terminal adapter, no new RH premise. |
| `Zeta23/Step4Compression/Common/RateLemmas.lean` | `eventual_strict_power_gap`, `cofinal_upper_le_eventual_lower_limit`, `zero_of_strict_rate_contraction` | Extend/instantiate for dyadic sequences and positive factors as needed. |
| `Zeta23/Step4Compression/Native/S5/LongRateComplete.lean` | `long_mobius_quotient_exact_rate`, `rh_of_long_mobius_cofinal_subpower_proved_rate` | This is the distinct long quotient. Do not assert equality with the new energy. |
| `Zeta23/Step4Compression/Native/S5Prefix/MertensBound.lean` | `mertensSum`, `signedPrefix_eq_mertens_sub`, `prefixMaxAll_le_of_mertens_bound`, `cofinal_prefixMaxAll_of_mertens` | General exponent and reciprocal-weight Mertens tails; the existing estimates are conditional. |
| `Zeta23/FromPNTPlus/MellinCalculus.lean` | `MellinOf1`, `PartialIntegration`, change-of-variable and Mellin convolution lemmas | Step-cell identity, holomorphy, exact Plancherel convention. Audit the transitive imports first. |
| `Zeta23/RHReference/Perron/LiteralPerronDirichlet.lean` and sibling Perron modules | `rightLinePerron_eq_tsum`, `rightLinePerron_eq_native_sum`; existing ramp calculations | New sharp-cutoff uniform-in-height lemma. Do not pass an unproved bound for reciprocal zeta as an unconditional theorem. Check reference-origin policy before any import; port only RH-free general calculus if needed. |
| `Zeta23/Step4Compression/Analytic/Perron/FiniteAbel.lean` | `finite_abel_perron` | Reuse finite Abel summation where its actual statement matches. |
| `Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtooth.lean` | `factorial_sawtooth`, `high_tail_sawtooth` | Useful floor identities; not already the complete energy. |
| `Zeta23/Step4Compression/Native/ParityInterpolation/FinitePopulation.lean` | finite factor-count and partition-square identities | Build actual squarefree count bounds and Jordan covariance. |

The existing source was read at the inspected pin; this table does not grant those modules fresh CI evidence or assert all their declarations can be imported under every scope. The pinned source-checker may prohibit additional reference paths. Establish exact transitive origins before choosing a reuse. Start by using `rg` in the pinned Mathlib source and narrow `#check` probes to locate `ArithmeticFunction.moebius`, real/complex powers, floor casts, inverse-zeta series, zeta nonvanishing, Borel–Carathéodory, three circles, Fourier/Plancherel, summability, matrix quadratic forms, compactness, finite probability and Hoeffding APIs. If an API is absent, prove the required general lemma in a separate module. Do not assume APIs available in a newer Mathlib also exist at this pin.

## 3. Formal contracts and representation choices

### ExactPrefixEnergy (A series)

- Define a total `rawWeight` and `repairedWeight` over naturals, zero at `d=0` and out of range; proof statements quantify `1 ≤ d` in arithmetic sums. Keep `ℚ` executable definitions for rational fixtures and an exact coercion theorem to the real analytic family. For arbitrary fixed real `o,e`, define the same explicit repair formula over `ℝ`. Do not define feasible weights via an arbitrary choice of a vector satisfying the equations, which would break source binding.
- Define `residual w x` with actual floor and the constant term 1; for linear combinations use constant term `β`. `energy` is a `tsum` of nonnegative terms; prove summability first to avoid Lean's default value for nonsummable sums. All formulas at `x=0`, pole 1, empty sums, dyadic `n=0` must be scoped correctly. For `R_J` exact prefix use the half-open interval `[1,J+1)`.
- Define `theta` as `1/2 + displacement`. Prove it agrees with the relevant supremum of actual real parts using the carrier/reflection lemmas. This avoids extra sup nonemptiness arguments. The analytic input is standard zeta theory, not `RiemannHypothesis`. In particular `Θ=1` is a separate elementary branch. Fix `o,e` before the asymptotic filter.
- Formalize scalar quadratic inequalities first: `∀ α : Fin 3 → ℝ, c*J*∑ i, (α i)^2 ≤ quad A α` and the upper analog. Only then derive matrix Loewner ordering if desired. Define `L` via Rayleigh quotient on nonzero real `α`, prove boundedness/nonemptiness and equivalence to the operator-norm expression as a secondary statement. No need for exact matrix square roots in the critical build.
- Represent all-scale upper as `∀ ε > 0, ∃ C > 0, ∃ n0, ∀ n ≥ n0, energy (2^n) ≤ C * (2^n : ℝ)^ε`. The cofinal receiver can be proved before the upper. Keep exact limits as `Tendsto` along naturals `atTop` with `n ≥ 1` eventually; avoid evaluating `log 1` denominators at zero when writing the proof.

### ThetaPrimeBands (P series)

- Use actual `ξ` and theta kernel, with normalization checked against existing `zetaZeroConfig.carrier`; explicitly handle multiplicity, conjugation, and no real strip zeros. Reuse an unconditional explicit formula for actual zeta where available. `P(z)=ξ(1+z)/ξ(1)` in the proof is a normalized transform, not the prime variable or a tensor price.
- Introduce distinct structures `Scale` (fixed q, δ; natural index u; m=q^u, X=m^(1/a)), `RegularBands`, `PrimeExcess`. Do not include prime excess as a field of `RegularBands`: the geometric lower uses regularity without arithmetic excess. Define actual finite prime set using a derived integer upper bound for `[Y,Z]` and exact membership of each scaled prime. Prove this sum equals the unrestricted finite-support sum for the band.
- Prove finite common-domain selection. Explicit rational endpoints and finite choices are enough; no oracle or floating tolerance may supply the universal quantifier over real dilations. Use the complete breakpoint set of all possible draws. Prove both endpoint and open-cell coverage and the exact trimming and support geometry. After proving existence for each large u, use classical choice to define a sequence. Do not assume q can be chosen after bands or after a parameter that depends on the lower construction.
- The first implementation can use the simplified fixed-zero witness in README §D1. The archived full convex-hull theorem is optional supporting research, not a prerequisite. Freeze the original B=26 mesh first; the subsequent mesh optimization is not needed for this proof.

### TensorComparison (T series)

- Represent finite based tensors by finite-index arrays, with an explicit partition/grouping of legs by positions and tensor product/restriction maps. Use dependent types or a universe-small encoding of finite formats with explicit reindexing equivalences. Do not quotient by arbitrary maps before proving the relations are congruences. Keep exact tensor support nonzero separate from extended-price `-∞`. Verify unit, zero, direct sum on a specified support, trivial legs, field change, local contraction, ordinary sum and product on concrete arrays first.
- In the common price record store `H` with actual values on all formats and the geometric axioms. `LocalPrice H F v λ` must be a type of functionals satisfying the universal domination rule. Its supremum at one tensor may vary by tensor; prove the product inequality on that sup from simultaneous construction, rather than assuming a single maximizing P for every tensor. Keep the pair `H,Jq` as one argument bundle with the actual lift comparison; do not make a new pair in the lower theorem.
- Define modular comparison using `∀ ε>0, ∀ c≥1, ∀ᶠ n in atTop, ∃ maps,...` and true height/selector bounds, with independent low/high errors. Preserve seeds in blocked comparison. Prove preorder/semiring properties including zero cases, then compare and prove geometric existence; no `ModularFlatExists` axiom. Implement dimension-two induction using the existing dimension-one bound, not a proof of the desired two-dimensional bound as a premise.
- Use the exact extended-real all-linear-coordinate compactification and graph closure of addition in ERH's virtual spectral algebra. Avoid representing infinity as an arbitrary large real. Provide finite cut certificate syntax (held value, residue tag, scalar, sum, product with all admissible splits, affine cuts, field congruence, etc.) with a soundness lemma on *every* permitted algebra. Keep semantic soundness distinct from a certificate search or evaluation at sample points.
- Represent `AdmissibleFamily regular H Jq` as actual per-scale centered arrays with metadata and separate proofs of all conditions of Definition 5.3 (see README E3). Do not include either desired comparison inequality in the definition. Ensure nonempty lanes and fixed q. For arithmetic theorem use `∀ F : AdmissibleFamily..., ...`; for geometric theorem use `∃ F : AdmissibleFamily..., ...` with the **identical** type and exact excess expression. Use one proof of per-lane estimates with the actual lane count, not a nonuniform argument applying only to bounded n. A bound on `Jq(Tplus)-Jq(Tlow)` is not the same target.
- Avoid new axioms even for compactness or tensor asymptotics. Lemmas needing mathematical work are *open obligations* in the registry, not `axiom`s, `opaque` values with asserted properties, `sorry`, `admit`, `unsafe` proof bypasses, generated declarations lacking actual proof terms, or hypotheses quietly carried into the final root. Conditional research wrappers may be useful for planning but must remain outside the unconditional closure.

### Terminal (C series)

Proposed mathematical contracts (these are not compiled Lean code):

```
actual_right_zero_to_regular_prime_excess :
  every actual right zero -> exists fixed parameters and q satisfying
  the lower theorem's independently proved threshold -> a regular family
  with common prime excess

native_tensor_contradiction :
  regular family + common prime excess -> False
  [constructed from proved common functional, associated residue,
   geometric existence and arithmetic upper, not axioms]

native_displacement_zero : displacement = 0
native_riemann_hypothesis : _root_.RiemannHypothesis
native_parity_energy_subpower : forall fixed o,e, subpower (energy o e)
native_three_source_compression_subpower : subpower compressionFactor
native_three_source_compression_bound : forall eps>0, exists C>0,
  eventually G_J <= C * J^(-1+eps) * A_J (quadratic-form sense)
```

The first contract above should be encoded with a premise `q` exceeding the independently supplied lower threshold rather than requiring it to construct that threshold. Formally split into `∀ fixed sufficiently large q, ...` after δ/zero are fixed and an independent `∃ q0,...` lower-construction threshold. This preserves the order and avoids an import from P into T or a circular dependency between the two. The terminal chooses a prime above the threshold using infinitude of primes. The actual `native_displacement_zero` can use `displacement_nonneg` and `exists_right_zero_of_lt_displacement` at `θ=1/2`; contradiction discharges the sole positive-displacement assumption. `native_riemann_hypothesis` then applies `.mp` to `displacement_zero_iff_stock_rh`. This is the one designated stock RH result on the new route. All other RH consequences must flow downstream, never back into its proof graph.

The cited general foundations (including Strassen asymptotic spectral comparison, field/valuation and compactness results, and CAT(0) tools) require matching pinned Mathlib proofs or explicit local derivations. In particular T10 needs the weak/asymptotic comparison in addition to T02’s strict version. The supplied papers identify those dependencies but do not constitute a self-contained reconstruction of every cited classical theorem.

## 4. Work-package order and independent lanes

Use `verification/WORK_PACKAGES.json` as the proposed proof DAG, with A-series (exact source and energy), P-series (theta and prime excess, P00 shared definitions), T-series (tensor foundations, comparison and construction), C-series (terminal). The dependencies listed are major work-package-level dependencies, not yet extracted kernel dependencies. Additional source lemmas may be discovered in reconstruction; update the proposed manifest with rationale and preserve predecessor evidence. Do not infer independence from a missing line in this plan.

**Wave 1 — fast independent support and literal contracts.** Freeze exact source specification, source hashes and independent expected theorem statements; build A01–A08, A13–A16, P00–P04, T01–T04. Prioritize a verified finite-source replay, the lower detector and the fixed-zero density witness. These can be reviewed and qualified without the terminal.

**Wave 2 — analytic completion and finite geometry.** A09–A12, A17–A18, P05–P10; ordinary tensor geometry and abelian-code identities, T05–T09. At completion we should have the exact analytic exponent theorem, actual regular prime bands conditional only on a displaced zero, and robust finite tensor primitives. Do not mark the terminal green.

**Wave 3 — the first critical path.** T10–T19: modular plane, blocked comparison, height, local envelope and common H/J. This is a substantial theorem implementation; run a separate minimal surface for each module rather than accumulating a monolithic uncompiled tensor codebase. T18 and T19 are the shared receivers for both arithmetic/geometric branches. Their expected types must be frozen before implementation, with all quantifiers retained.

**Wave 4 — comparison branches in parallel.** T20–T28 arithmetic and T29–T36 geometry. The branches share exact definitions, ordinary foundations, H/J and read/probe rules; isolate only the dependencies genuinely needed. Each branch independently proves its bound from the actual source-defined record. Do not let the geometric proof consume the prime excess, or the arithmetic proof consume the geometric lower.

**Wave 5 — terminal and audit.** C01–C04. Compose on one exact family, discharge the displaced zero, specialize energy and compression, use existing terminal interfaces only after proof and source qualification. Then examine whether the newly proved stock RH supplies the original canonical terminal through a transparent *downstream* adapter. Do not promote held S1/S2/S3/M48/S5/S5.P assertions individually just because RH is proved; their distinct types, physical hypotheses and independent-supplier meanings require their own proofs. Preserve existing claim IDs and histories.

### Which work should not be on the critical path

Full ERH/GRH/Artin continuation, general Hodge comparison ACH B–H, every-dimensional modular flat beyond the plane, spectral Hilbert-space invariance beyond actual applications, full convex-hull distance identity, optimized mesh, fixed-coefficient compression 3, numerical potential fitting. Keep them if existing research needs them, but do not require them for the classical terminal. Some general foundations (field extensions and scalar comparison, ordinary CAT(0), modular next-flat mechanism) are used even by the rational case and cannot be omitted without replacement proofs.

## 5. Encabulator integration: discovery and independently checked finite algebra

The Encabulator is a certificate producer, not an analytic authority. Preserve the Round 8 certificate archive and exact engine pin `f8169b150b069919f16097961994059162c61d1e`. Round 8 actually produced 34 accepted certificates, 34 rejected witness mutants and 34 rejected changed targets, with the J=128 resource refusal retained. These are historical source-bound results, not new execution here.

For A series, feed actual repaired rational weights, covariance, Gram matrices, count/coordinate SOS, reciprocal-tail inequalities and parameter identities. Prove in Lean that the exact source generator maps to the native rational instance; compare against an independently authored literal fixture rather than deriving expected values from the constructor. For P series, certify cell lengths, rational endpoints, valuations/denominator bounds, polynomial margin arithmetic and the finite membership breakpoint sweep. Hoeffding and the all-scale existence proof remain ordinary mathematical lemmas. For T series, use exact finite field matrices, code support/rank, integral exterior identity, tag proof DAGs, polynomial ideal reductions and ordered window/carry identities. A Lean checker must prove `Check input certificate = true -> exact_statement input`; a receipt alone cannot establish the consequent. For real analytic inequalities require separately formalized estimates or proof-producing exact enclosures with a proven approximation theorem. Do not fit a finite model and assume its limiting properties.

Replay the retained Round 8 bundle separately from this specification (download link in README; `python3 round8/replay.py` at its extracted root). New tests should preserve negative controls and capacity refusals. Do not modify the existing rational-size limits simply to turn a refusal green. The user's original frozen parity weights, signs and repair intervals are part of the proof identity. Preserve original bytes in the source manifests and add new records instead of editing historical receipts.

## 6. Exact qualification plan (adapt, do not bypass, existing gates)

At the inspected PR340 pin `.github/workflows/step4-pr340-native-pair.yml` calls `verification/step4-pr340/qualify_research.py` for `prepare`, `stock`, `alternate`, `verify-stock` and `verify`, and the central `verification/step4-pr333/integration-20261209/native/qualify.py` driver has exact 48-root scope plus named supplemental scopes. The existing scopes do not cover our proposed roots automatically. Add a dedicated R8 qualification profile, initially independent of canonical publication. Do not run these commands claiming a nonexistent `r8` scope is already registered. Read the actual scripts and their flags when implementing the adapter.

For each scope:

1. Freeze exact input pins, source blob/sha256 inventory, full theorem types, universes, binder kinds and approved imports. Independent expected fixtures should be authored from the mathematical contracts **before** the proof bodies. Candidate and fixture history must be distinct; they must not both be generated from the candidate's type. For analytic support, forbid unconditional RH in transitive closure. For the new terminal, authorize *only the designated new root* as a statement of RH, and forbid prior unconditional stock RH or equivalent-strength imported results except the proved native precursor chain. An unchanged old gate that bans every unconditional RH theorem cannot simply be turned off: implement a narrower, explicitly reviewed terminal-specific allowlist and check the dependency subtree, keeping the support gate unchanged.
2. Do a narrow local build with the pinned runtime and exact dependencies: `lake env lean <actual new file>` for initial elaboration and `lake build Zeta23.Step4Compression.Native.ExactPrefixEnergy.<ActualModule>` for a real added module (names illustrative until added). Do not count these as full qualification. Independently compile a consumer with the intended theorem type and `#print axioms`; only `propext`, `Classical.choice`, `Quot.sound` are permitted by the inspected native policy. Reject sorryAx and custom axioms, unsafe trust shortcuts and postulated mathematical typeclass instances. Check the actual proof term, not just grep.
3. For the formal scope run the existing-style private stage with absent output directories, authenticated Lean runtime, exact dependency source fetching and fresh stock compile. Retain all command logs, exit codes, exact positive and negative comparator probes, fresh objects, source/closure inventories, and four-channel dependency graph (type, value/proof, structural, instance). Inspect origin of every reachable constant. Detect cycles, forbidden external endpoint imports, unresolved references, weakened theorem types and a vacuous `AdmissibleFamily`.
4. Repeat on two genuinely separate private stages with full dependency rebuilds. Existing host runtime pins recorded in the source README: Linux Lean 4.33.0-rc2 archive SHA-256 `48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c`; Lean4Lean pin `5518bf83860bab48e8d53f1f447cdd6c50c30c3f`, Batteries `76e1c118b0700b4ceafe99532e887d6431625e1a`. Re-authenticate these using repository scripts, not just this document. Keep stable logical compilation paths for raw object comparisons. A cache repeat does not replace two full dependency rebuilds.
5. Run the independent alternate kernel replay on the real proof payloads after valid and invalid control payloads. Split alternate jobs into manageable small root partitions as PR340 does (currently at most six roots per alternate partition), but require complete root coverage and fresh artifact binding. Setup failure, exit -9, timeout or a missing job result are not success or a negative-control pass. Keep every failure explicitly reported.
6. Run source validation and canonical freshness as separate gates; the canonical S3-generated-state pipeline has its own freshness requirements. Do not claim compiler pass from a source-only green. Only after all expected roots and both independent runs match, review the scientific meaning and request explicit manual admission. The old scopes, original hashes, historical generated products and active failure holds must remain intact.

Example target commands for a *newly implemented* qualification profile (schematic names; use actual reviewed flags):

```bash
# Source gate before proof execution
python3 -B verification/step4-native-r8/test_scope.py
python3 -O -B verification/step4-native-r8/test_scope.py
# Reuse the authenticated host-runtime and dependency-fetch routines.
# Add actual prepare/stock/alternate/verify profile to the existing framework.
# Never report these illustrative commands as already executed.
```

## 7. Mandatory falsification tests

The terminal claim must fail closed if any of the following mutations are introduced. A missing import or setup crash is not a meaningful rejection; each mutation must reach its intended semantic/type/certificate check.

| Mutation | Expected gate |
|---|---|
| Change prefix Möbius sign, source parity, endpoint, or one repair denominator | Source identity, literal finite fixtures, exact moment equations |
| Include d=0 or exclude k=J+1 | Index-domain and step-integral tests |
| Drop zero mean or balance; evaluate uncancelled pole at 1 | Repair/Mellin exact statement and pole negative control |
| Replace complete `tsum` by finite prefix | Exact type comparator and source residual fixture |
| Remove uniform-in-height factor or omit horizontal contour edges | Sharp Perron literal statement / proof dependencies |
| Sum overlapping Gram estimates without factor 1/2; restrict alpha to simplex | Universal quadratic-form fixture |
| Use selected dilation, selected endpoint list dependent on a favorable draw, or untrimmed membership | Common-domain universal theorem and breakpoint controls |
| Choose q after bands; change m/X ratio or margin | RegularData and theorem-type/quantifier fixtures |
| Pick unrelated H and J; replace supremum over all local P by one arbitrary P | Common-functional exact type / common bundle equality |
| Reduce output alphabet modulo q before coefficient reduction | Centered-label exact rank control: 0 and q remain distinct |
| Test finite directions only; add tags at 0+0; drop a product splitting; ignore boundary cuts | Virtual algebra semantic certificate rejection |
| Allow a different T for upper/lower, require prime excess to construct lower, or subtract only the read increment | Exact family-composition and admissibility field probes |
| Replace proof by RH premise, preproved external endpoint, new axiom, or unverifiable generated object | Independent expected type, axioms, closure origin, kernel replay |

## 8. Shortcuts and strict alternatives

An attributed source-port of the upstream Lean proof may be considered in a separate reproduction branch if the objective changes from the **printed-route** native reconstruction to simply obtaining a self-contained Lean proof inside the repo. In that case compute the complete upstream declaration dependency closure at the pinned commit, preserve original license and attributions, port low-level source to the local Lean/Mathlib epoch, and prove exact correspondence of types/normalizations. Upstream `Main.lean` was inspected and composes `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound`; its printed-proof scale is different, so importing its terminal or assuming its intermediate theorem types fit the theta band is not an acceptable shortcut here. Do not vend it as a new independent result. The upstream scope note does not certify every general printed tensor theorem; actual native compatibility must be established.

For a truly independent new Zeta23 argument, target the cofinal subpower of one actual repaired parity energy directly, or the earlier native theta distance upper. Both remain mathematically open absent the external tensor argument. The exact exponent and Gram conditioning eliminate many irrelevant numerical optimization tasks, but do not solve the supplier by themselves.

## 9. Definition of done

- Exact source family and actual zeros bound to the proven analytic energy/compression theorem, no weakened domain or missing tail.
- Actual regular prime data obtained from any fixed right zero with the prescribed uniform dilation margin.
- Native proofs of all live tensor predecessor claims, including modular plane, adelic height, same H/J, full universal tag soundness, upper/lower with shared family. No unproved hypothesis equivalent to RH in their closure.
- One terminal proof term using the existing displacement equivalence, all expected type/binder/universe checks and allowed-axiom/complete-closure audits passed at the exact head; two clean authenticated stock builds and all independent checker partitions passed.
- Downstream source-energy and Gram upper consequences verified, with exact quantifiers; no unrequested fixed-factor or rate promotion.
- Manual scientific admission and source policies updated only after evidence, with prior claims and failure holds preserved.

Until all of these are satisfied, report `SPECIFICATION_ONLY` or the appropriate narrow support result, never `RH_PROVED`. This build specification itself was prepared and statically checked; no new Lean build or Encabulator campaign was executed during its creation.
