# GWIN handback — 9 December 2026

## Disposition

**PARTIAL IMPLEMENTATION / SOURCE REHEARSAL PASS / FORMAL QUALIFICATION BLOCKED.**

This review candidate starts at PR #333 head `35de178dbbca5700ec884f368ec7849075a296fe`, tree `d5de256b4896caeb40e51479943992fd6701e4c7`. Live readback confirmed the same head, an open draft and unmerged PR, and main at `f6471f0e2027e2aaaca1315e0768826ee01e5840`.

The assignment's completion criterion was not met. No new GWIN unit or composed Family 003 root is qualified by this handback. No target theorem reached successful Lean compilation. No new axiom report, transitive proof closure, independent repeat, alternate-kernel receipt or scientific admission was obtained.

The exact Lean executable was acquired and executed:
`Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
Its binary SHA-256 was `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`; release archive SHA-256 was `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`. Mathlib source `56a005855ea17e0b0958f73ec801ae140b0a1679` was checked out. These establish runtime/source availability only, not a proof result.

Official compact-stage preparation failed during an archived Git fetch (`Proxy CONNECT aborted`). A narrower pinned Mathlib stage was then attempted. The executor became offline before a Lean proof check completed, with `exec-server transport disconnected; failed to resume exec-server session: recovery timed out after 45s`, followed by 502 errors. Attachment upload was blocked by the same outage. The cloud GitHub connection preserved faithfully recovered review files in the initial review commit `12cb69239b2105fab336e51c43a06209533309f9`.

The executor subsequently recovered. The complete Family 003 manifest was recovered byte-for-byte, and normal/optimized Python controls were rerun with saved logs. Pinned cache setup first encountered a stale lock, then storage exhaustion while materializing Cli. Relocating only the temporary stage allowed all 42 cache-client build steps to complete. Its 2,846-file narrow cache download was then killed with subprocess return code -9 after approximately 704 downloads. The record establishes termination, not a proven out-of-memory diagnosis.

An exact-body, Linarith-only centering helper was submitted to Lean 4.35.0 with one thread. It exited 1 before theorem elaboration because `Mathlib.Tactic.Hint.olean` was absent. The wrong-sign control was consequently not run. Gamma.Basic.olean also remained absent, so gamma target checks did not run. See `classical-check/execution-receipt.json`, its actual compiler log, and the raw setup logs in `runtime/`. These outcomes are environment failures, not mathematical proof failures.

## Source and workflow evidence

- PR: https://github.com/HMarcusWH/zeta-23-lean/pull/333
- Source-composition run: https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/job/148369593866
- Source-composition archive: https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/artifacts/16295860370
- Family 003 job: https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842/job/148369606307
- Current alternate-kernel run: https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795318
- Historical GWIN.02 archive: https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301200896/artifacts/16291155533

The actual source-composition log was read and confirms 17 normal and 17 optimized policy tests and a source-only success. The source receipt explicitly retains `proof_acceptance=false`. At the latest observed readback, Family 003 and the current GWIN.02 alternate job were queued. Historical GWIN.02 evidence belongs to `14d2110269f8391ea99685a623546a272b369e75`, not this candidate or current head.

## Implementation changes

### Signed gamma window

Changed:
- `Zeta23/Step4Compression/Analytic/GWIN/GammaWindow.lean`
- `Zeta23/Step4Compression/Analytic/GWIN/OriginalGammaTails.lean`

Both private positive-rate gamma-integral proofs now use `Real.integral_rpow_mul_exp_neg_mul_Ioi` directly, preserving the real integral and factorial normalization. The old complex cast was not tested, so this is not described as an observed compiler failure repair.

Added:
`Zeta23.Step4Compression.Analytic.GWIN.gamma_signed_mean_uniform_eventually`.

For fixed `R > 3`, actual common moment premises, `k = Nat.ceil (t^2/9)`, and `Z = k!/3^(k+1)`, it exposes, eventually and uniformly for `0 <= X <= exp t`:

```text
|integral v>0, v^k exp(-3v) (E v - X E' v)| / Z
  <= 3t(1+X)(3/R)^k
  <= exp(-t)/4.
```

The existing frozen GWIN.03 fixture tests the first inequality at arbitrary k. The full eventual estimate was previously assembled within GWIN.06; the new theorem and supplemental explicit consumer make that obligation separately reviewable. GWIN.02 source remains unchanged.

The original combined mean probe is preserved as `GammaMeanCombinedProbe.lean`. Final review split it into a Mathlib-only `GammaMeanExpected.lean` and separate `GammaMeanCheck.lean`. Those two split files were authored after the outage and remain uncompiled. Stage the expected file as logical module `GammaMeanExpected` before running the consumer. The archived signed-window audit describes the pre-outage combined probe; this paragraph records the subsequent separation.

The actual GWIN.04 and GWIN.05 candidates already exist in `OriginalGammaTails.lean`. They must not be reported missing because the packet's planned file was `GammaTails.lean`.

GWIN.06 already has a new signed-window candidate using fixed lower/upper tilts 6 and 1. Its direct body does not call the old window theorem. This direct source observation is not a certified transitive exclusion result. The original factorial tail units remain separately mandatory.

### Classical centering extraction

Added:
`Zeta23/Step4Compression/Analytic/GWIN/FixedConductorCentering.lean`.

New native declarations:
- `Zeta23.Step4Compression.Analytic.GWIN.abs_le_of_opposite_diagonal_samples`
- `Zeta23.Step4Compression.Analytic.GWIN.stretched_tail_of_diagonal_oscillation`
- `Zeta23.Step4Compression.Analytic.GWIN.stretched_tail_of_count_and_diagonal_window`

The first has the literal conclusion `|v| <= epsilon + delta` from `w <= epsilon`, `-z <= epsilon`, `|w-v| <= delta` and `|z-v| <= delta`. Coefficients zero and two in the diagonal signed window supply the two opposite samples. The oscillation estimate transfers them to the same point. This yields eventually

```text
|R(exp v)| <= exp(-v) + exp(-v^(11/20))
          <= 2 exp(-v^(11/20))
          <= exp(-(1/2) v^(11/20)).
```

The arithmetic `Continuation.stretched_tail_of_diagonal_oscillation` retains its existing signature as a wrapper. `primeError_stretched_of_fixed_conductor_count` instantiates the generic proof using the original lambdaClass, density `1 / phi(M)`, and centered logarithmic-derivative constant. All six original declaration signatures in `FixedConductorQuadraticSelector.lean` were compared against the baseline and preserved after whitespace normalization.

A separate negative Lean control supplies `z <= epsilon` where `-z <= epsilon` is required. It has not been executed and must reject before any acceptance claim. The resumed extracted-helper attempt stopped at a missing import before proof elaboration; its preserved negative control is explicitly NOT_RUN.

### Family 003 qualifier

Changed `verification/step4-pr333/qualify_family003.py`; added `expected/Family003Expected.lean` and `test_family003.py`.

The supplemental expected fixture explicitly states the external nonvanishing proposition and four arithmetic conclusions. It does not import the candidate selector or define the expected RHS by aliasing the candidate proposition. It is new, not part of a historical fixture freeze.

The full external proposition retains the principal-character exception:

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
  (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
  _root_.DirichletCharacter.LFunction χ s ≠ 0
```

The qualifier now requires all five named rigid type-comparison results, uses the existing fail-closed axiom parser, checks the actual dependency revisions and patch hashes, and provides a source-only mode. Missing proof stages are explicitly `NOT_RUN`; source/stock output is not final qualification.

The executed qualifier SHA-256 is `33c1cf1057329916992dc64b205edf725382c2ed56ea050acf8f0826af7007b8`. Source-only reconstruction exited 0.

## Per-unit ledger — all seven frozen GWIN units

Prefixes of the expected types below are `Step4PR333Expected.`.

| Unit | Root suffix | Actual source | Expected proposition | Disposition in this handback |
|---|---|---|---|---|
| GWIN.01 | common_polar_moment_radius | GammaMoments.lean | Weighted.GWIN01 | Existing actual-source candidate; no new stock/type/closure/kernel receipt |
| GWIN.02 | gamma_weight_normalization | GammaMoments.lean | AdditionalWeighted.GWIN02 | Unchanged; historical diagnostic acceptance only |
| GWIN.03 | gamma_signed_mean_uniform | GammaWindow.lean | GammaSuccessor.GammaSignedMean | Raw candidate retained; full eventual uniform theorem added; uncompiled |
| GWIN.04 | gamma_lower_tail_subexp | OriginalGammaTails.lean | GammaOriginal.LowerTail | Original factorial signed-loss candidate retained; integral helper changed; uncompiled |
| GWIN.05 | gamma_upper_tail_subexp | OriginalGammaTails.lean | GammaOriginal.UpperTail | Original upper-tail signed-loss candidate retained; integral helper changed; uncompiled |
| GWIN.06 | exists_window_sub_mul_le_gamma | GammaWindow.lean | GammaSuccessor.GWIN06 | Existing tilted signed-window candidate retained; no full exclusion/qualification receipt |
| GWIN.07 | gamma_second_scale_rebase_receiver | SecondScale.lean | Rebase.GWIN07 | Existing conditional actual-source receiver; no new qualification |

The packet's `verification/step4-pr333/expected/gwin/ExpectedTypes.lean` path does not exist. Current CANDIDATES.json and the actual expected files determine routing.

## Family 003 authenticated source receipt

| Item | Identity |
|---|---|
| OpenAI source | 231fff3d84657fd4e36282e32c099d048bbe6b68 |
| OpenAI tree | a5b0bb52896770a26d9f7f02c1e5f78238a4aff7 |
| Upstream Lean | 4.34.1 |
| Upstream Mathlib | d13f23b723b8a846827a245b89c10fc7d3f11612 |
| Replay Lean / Mathlib | 4.35.0 / 56a005855ea17e0b0958f73ec801ae140b0a1679 |
| PNT revision | c39a751132c88b6e8080b74c74023fd95b3d8be0 |
| PNT patch SHA-256 | 0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82 |
| PNT patched tree | b7d455a31f9799c7b2b3485f3627f394db356064 |
| Rellich revision | 70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23 |
| Rellich patch SHA-256 | 0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8 |
| Rellich patched tree | bfcc493ea4ec5071682badfba06ea30c0f40c2eb |
| Upstream manifest SHA-256 | b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168 |
| Full upstream receipt SHA-256 | 3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b |
| Source-only summary SHA-256 | 37d4cfe82d4f4bdaba837ddbbfea2dbe0cb3e6a8902ea14d54c4989997a1252a |

Actual closure: **2,943 source modules = 2,924 OAI + 4 PrimeNumberTheoremAnd + 15 RellichKondrachov**. These are source imports, not a Lean proof-dependency closure or accepted declarations.

The complete 572,727-byte, 2,943-entry upstream receipt was recovered after the executor returned. It is included as `family003-upstream.json`, and both the local file and immutable Git blob were checked against the recorded SHA-256 `3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`. The earlier `family003-recovery.json` is retained as outage-time history; `family003-final-evidence.json` supersedes its availability limitations. The archived source summary inherits an S3 `fixture_freeze` field from `s3_direct.identity()`; that field does not freeze the new Family003Expected fixture.

## Tests and controls actually observed

| Check | Normal | Optimized | Scope |
|---|---:|---:|---|
| test_assembly.py | 6/6 PASS | 6/6 PASS | Registration/source-policy tests |
| test_family003.py | 8/8 PASS | 8/8 PASS | Positive/negative qualifier controls |
| Family 003 source reconstruction | exit 0 | not repeated | Exact source/patch/import authentication |
| git diff --check | PASS at observed edits | n/a | Patch whitespace |
| Lean binary version | PASS | n/a | Compiler identity only |
| New Lean proof compilation | NOT COMPLETED | n/a | No proof acceptance |

The Family 003 negative controls reject missing/repeated/wrong exact-type roots, missing/repeated/unapproved axiom reports, unregistered imports, existing checkout reuse, and source-only execution that tries to invoke the compiler or emit a stock-acceptance receipt. The post-recovery reruns produced all four raw logs and `family003-controls.json`. They repeated the 6/6 assembly and 8/8 Family 003 successes in normal and optimized modes on byte-identical source. No source-only reconstruction rerun was needed. The extracted Lean helper's exit-1 import failure is recorded separately and is not a successful negative control.

## Mathematical audit and receiving ranges

Signed moments, full coefficient interval, fixed prime pair and actual arithmetic normalization are preserved at source level. The actual polar sign is untwisted minus twisted multiplicity over `phi(M) s(1-s)`, equivalently negative untwisted and positive twisted coefficients over `phi(M) s(s-1)`.

For the Family 003 linear choice, alpha=5/48 satisfies `24 alpha - 2 = 1/2 > 0`. Constants can therefore be absorbed after a common threshold, uniformly over `0 <= A <= exp T`. For T>=24, `T <= 24T <= T^2`. Substitution `T' = T^2/24` gives the quadratic clock and preserves both the coefficient envelope and exp(-T) residual.

| Analytic input | Selector | S1 receiving range | S2 coefficient-one range |
|---|---|---|---|
| x^(-5/48) tail | 24T and rescaled T^2 | kappa >= 19/16 | 43/48 < beta < 1 |
| Closed x^(-1/8) tail | 24T and T^2 | kappa >= 9/8 | 7/8 < beta < 1 |
| Classical stretched-exponential tail | T^2 | No positive power decay supplied | No beta<1 supplied by this estimate alone |

A fixed multiplicative constant cannot be absorbed at the exact beta=7/8 endpoint without an exponent gap. None of these restricted statements supplies the full critical-line range.

For the classical count, CRT gives reduced fibers of size d-1; the quadratic weights sum to d-1, yielding exactly density `1/phi(M)`. The d-divisible remainder consists of powers of d and is bounded by log x. Abel subtraction cancels the same normalization constant. Opposite diagonal samples are essential to obtain an absolute centered bound.

## Exact remaining inputs

### GWIN support

Existing bodies have not been independently qualified on the required stage. The first actual-source root to check is
`Zeta23.Step4Compression.Analytic.GWIN.common_polar_moment_radius`,
followed by all seven exact expected-type consumers, full axiom/closure/exclusion checks and independent kernels. There is no demonstrated mathematical counterexample in this audit, and no fabricated missing paper lemma is substituted for the execution blocker.

### Family 003

First external theorem to accept at the project epoch:
`OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`.

First actual decay receiver:
`Zeta23Arithmetic.Research.Step4Compression.Continuation.primeError_power_tail_of_seven_eighths`.

Then qualify the four composed roots separately:
`Step4Family003.linear_selector`,
`Step4Family003.quadratic_selector`,
`Step4Family003.closed_populations`,
`Step4Family003.restricted_populations`.

The tested qualifier requires a fresh authenticated compact receiver stage and its matching `s3-source.json`; the narrow GWIN stage used for the attempted checks cannot substitute. The default Family 003 runner now performs source authentication and provisional stock exact-type/axiom checks when the environment is complete. Full dependency closure, independent repeat and alternate kernels still need their separate reviewed orchestration; this patch does not implement or claim those gates.

### Classical alternative

For each fixed actual `P : Parameters`, the missing analytic input is:

```lean
FixedModulusAPVK (P.N₀ * P.d) ∧ FixedModulusAPVK P.d
```

A broader sufficient result is `∀ q : ℕ, 0 < q → FixedModulusAPVK q`; q=0 must not be included. The proposition asks for positive constants C,c, all reduced classes modulo q and eventual actual von Mangoldt progression error bounded by `C*x*vkRate c x`.

Koukoulopoulos, *Pretentious multiplicative functions and the prime number theorem for arithmetic progressions*, arXiv:1203.0596v3, Theorem 1.1 (PDF p.2), supports this conventional fixed-modulus input: take A=1 and eventually x>=exp(q). The theorem already handles real characters through Siegel's result, with ineffective constants. This citation is not a Lean implementation.
https://arxiv.org/abs/1203.0596

## Provenance and integration boundary

Retained polar/prime-error arithmetic is credited to Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`. The external Family 003 route retains OpenAI and its actual patched dependency identities. The native centering helper is generic, but its actual arithmetic instance still depends on the retained IsPolar/M51 inputs.

There are no new project axioms, sorry/admit placeholders, weakened targets, changed original frozen expected files, source-seal edits or global claim promotions in this candidate. New helper and fixture code remains uncompiled. Source reconstruction, Python controls and paper reasoning are separate evidence classes.

Integration requires review of the scoped delta, exact compiler/type checks, required dependency cuts, complete kernel receipts, and the normal source-composition/seal process. This branch is a review candidate only. RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.
