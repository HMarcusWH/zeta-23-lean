# R3 GWIN — Family003 and original Gamma qualification audit

## Result

The unchanged Family003 source rehearsal passed afresh for 2,943 authenticated
modules. No Family003 target theorem was compiled or qualified. A fresh narrow
compiler probe stopped at missing pinned `GaussSum.olean`; the unchanged alternate
preflight failed at Bubblewrap's network-namespace operation. The existing
analytic controls passed 25 tests in each Python mode.

A separate, reproducible provenance defect prevents the original seven-root GWIN
scope from reaching compilation: four currently registered fixture files contain
published parser/name/scope repairs, but the qualifier still requires their bytes
to equal earlier freeze commits. The unchanged `scope('gwin-original')` actually
exited 1 with `ValueError: fixture freeze differs`. This is a source-authentication
failure, not a rejection of a mathematical proposition.

No tracked source, fixture, registry, seal, compiler pin, package pin or PR was
changed by this audit. `proof_acceptance=false`, `independent_supplier_admitted=false`.
All seven original GWIN dispositions and `RH_OPEN / C1_OPEN /
STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged.

## Source identity and live CI

- Assigned head: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
- Assigned tree: `5065d9c3573765299fa37fc03ae72edc8f6b9a4d`.
- Read-only reference checkout: `/workspace/scratch/76d4383f8447/pr333-r2`.
- Root coordinator separately observed live PR head
  `832323de1f765f7a8f703ef5ff3e74a9a7a162e9`, open/draft/unmerged, and a
  four-commit/eight-path delta without GWIN changes. This audit remains bound to
  the assignment head; ancestry does not transfer qualification.
- Current-head paper run `48439190743` returned 11 queued jobs. Family003 job
  `148786003130` had no steps or compiler log. The complete returned payload is
  `live-paper-jobs.json`. No duplicate CI was launched.

## Executed evidence

All paths below are relative to this report's directory.

| Check | Result | Receipt and raw evidence |
|---|---|---|
| Original Family003 source-only qualifier | Exit 0; 2,943 modules | `source-rehearsal-invocation.json`, `source-rehearsal.log`, `source-rehearsal/upstream.json`, `source-rehearsal/family003-source-only.json` |
| First external source dependency probe | Exit 1; missing GaussSum object; no output object | `external-first-source-probe.json`, `external-first-source-probe.log` |
| Real alternate-checker preflight | Exit 1; no pass marker, zero target checks | `alternate-preflight-invocation.json`, `.log`, `alternate-preflight/` |
| Existing analytic controls | 25 normal + 25 optimized passed | `analytic-controls.json`, normal/optimized logs |
| Original GWIN scope authentication | Exit 1; `fixture freeze differs` | `gwin-original-scope-validation.json`, `.log` |
| All seven original source mappings and five fixture identities | Audited; current registered hashes match | `gwin-seven-source-audit.json` |
| Authenticated compatibility byte transforms | Exact postimages; intended wrong-preimage controls rejected | `overlay-byte-audit.json` |
| Current pinned dependency object inventory | Header-only census, not proof closure | `header-cache-census.json`, `census_headers.py` |

The source rehearsal ran 10 December 01:40:47–01:41:34 Stockholm time
(00:40:47–00:41:34 UTC). Its upstream receipt SHA-256 is
`3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`, exactly
the retained historical manifest. A repeated source identity is not a repeated
kernel proof.

## Reproducible original-fixture failure

`integration-20261209/analytic/qualify.py` checks each current fixture against its
registered SHA-256 and committed bytes, then checks ancestry and literal byte
equality with the old `freeze`. Every current hash matches and every old freeze
is an ancestor. The following byte comparisons fail:

| Fixture | Original freeze | Current bytes equal freeze | Later published repair |
|---|---|---|---|
| `WeightedExpected.lean` | `3a868b8e27a159247391a1b691eb5886a42310fa` | No | namespace/open correction and explicit `Zeta23.zetaZeroConfig`; last change `46e3063f8931354e04540e227074ed683371cc70` |
| `AdditionalWeightedExpected.lean` | `3a868b8e27a159247391a1b691eb5886a42310fa` | Yes | none |
| `GammaSuccessorExpected.lean` | `c3102a679e95b86591791a583947d233afebeaec` | No | `exp (...)` parser spacing; `6b2e219f8984022e64e4c7126b36cc64a80ae158` |
| `GammaOriginalExpected.lean` | `45a67d38b20449dd2662a8bb7ba41c91a128189d` | No | `Nat.ceil (...)` and `exp (...)` parser spacing; same M39 successor |
| `RebaseExpected.lean` | `bbbeea9001d8cf784c70e217fa9afd24cc41951f` | No | `open scoped Finset`; `ad5f5905baec10993596b390f4c39ce026fbd488` |

The actual scope-validation call ran 01:44:23–01:44:25 Stockholm time and exited
1. Its source qualifier SHA-256 was
`204b212b93e94aae72023b7a6482932099e2b931b0ca17854cc1b1701cd20c07`.
The raw diagnostic ends:

```text
File ".../analytic/qualify.py", line 89, in scope
  require(git("show", fixture["freeze"] + ":" + fixture["path"]) == data, "fixture freeze differs")
File ".../m36_policy.py", line 14, in require
  raise ValueError(message)
ValueError: fixture freeze differs
```

The trace shown here abbreviates paths only; the raw log contains the complete
trace. This exception is not an intended mathematical negative control.

`gwin-fixture-provenance-proposal.json` gives the original/current Git blobs and
exact published successor commit for each file. The five `*-freeze-delta.patch`
files preserve actual diffs, including an empty diff for the unchanged fixture.
The central repair should authenticate explicit successor transformations while
preserving each original freeze. No freeze, expectation or registry was rewritten.

## Original seven-unit routing and mathematical scope

| Unit | Actual source module under `Zeta23.Step4Compression.Analytic.GWIN` | Root | Exact expected origin |
|---|---|---|---|
| GWIN.01 | `GammaMoments` | `common_polar_moment_radius` | `Step4PR333Expected.Weighted.GWIN01` |
| GWIN.02 | `GammaMoments` | `gamma_weight_normalization` | `Step4PR333Expected.AdditionalWeighted.GWIN02` |
| GWIN.03 | `GammaWindow` | `gamma_signed_mean_uniform` | `Step4PR333Expected.GammaSuccessor.GammaSignedMean` |
| GWIN.04 | `OriginalGammaTails` | `gamma_lower_tail_subexp` | `Step4PR333Expected.GammaOriginal.LowerTail` |
| GWIN.05 | `OriginalGammaTails` | `gamma_upper_tail_subexp` | `Step4PR333Expected.GammaOriginal.UpperTail` |
| GWIN.06 | `GammaWindow` | `exists_window_sub_mul_le_gamma` | `Step4PR333Expected.GammaSuccessor.GWIN06` |
| GWIN.07 | `SecondScale` | `gamma_second_scale_rebase_receiver` | `Step4PR333Expected.Rebase.GWIN07` |

All seven remain unpromoted; no new canonical stock, closure, repeat or alternate
receipt was obtained. Their exact source blobs, SHA-256 values, frozen statements
and route rows are preserved in `gwin-seven-source-audit.json`.

The literal quadratic Gamma obligations retain `k = Nat.ceil (t^2/9)` and
`Z = k!/3^(k+1)`. Signed mean normalization retains
`3*t*(1+X)*(3/R)^k`; the absolute value is outside the signed integral.
Lower/upper tails concern the negative contribution of `H-exp(-t)`, not unsigned
energy. GWIN.07 retains the actual same-witness rebase receipt and coefficient
order; it does not supply independent arithmetic affordability.

The separate M51 core had historical stock results on Round 2, but was not
recompiled in this audit. M51 fixes a common radius/constant and produces an
interval `[T,C*T]` with pair-dependent `C`, using linear-order moments. This
does not replace the original quadratic-order Gamma fixtures and does not imply
deterministic selection at `24*T`.

The centering source retains opposite signed samples from coefficients zero and
two; it first obtains an absolute bound and only then absorbs the factor two.
No extracted diagnostic from Round 2 is relabelled as full original-root
qualification.

## Family003 original sources and exact six roots

- Original external repository: `openai/math`.
- Original revision: `231fff3d84657fd4e36282e32c099d048bbe6b68`.
- Original epoch: Lean 4.34.1, Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Replay epoch: Lean 4.35.0, Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Imported source population: 2,924 OAI + four PrimeNumberTheoremAnd + 15
  RellichKondrachov = 2,943.

The six checked-target identities, all currently unexecuted here, are:

1. `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`.
2. `Zeta23Arithmetic.Research.Step4Compression.Continuation.primeError_power_tail_of_seven_eighths`.
3. `Step4Family003.linear_selector`.
4. `Step4Family003.quadratic_selector`.
5. `Step4Family003.closed_populations`.
6. `Step4Family003.restricted_populations`.

The receiver-only scope repeats target 2; it is not an extra root. The independent
external fixture is `Family003Expected.lean`; the receiver fixture is
`analytic/FamilyReceiverExpected.lean`. Both are later-authored supplemental
expectations and are not represented as historical pre-candidate freezes.

The nonvanishing statement preserves every positive modulus and character and
the full principal exception:

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
  (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

Original publication/source:

- https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/003.md
- https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean

These are source claims until the required qualification completes.

## Current dependency and environment blockers

The original Round 2 `/home/agent/r2-gwin-work/mathlib` and temporary external
stage were already absent before this audit. The old workspace Mathlib symlink
was dangling. Its past successful receipts were not applied to present files.

The fresh first-source probe used authenticated
`OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates`, source SHA-256
`e3699b0164e7d25f292cfa429ee3ec9c0ab0cf4444cffc705ca57493ff006b13`, and compiler
binary SHA-256
`bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.
At 01:41:52 Stockholm time it failed before source-body elaboration because
`Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum.olean` was missing
from the surviving pinned `ea6e8b13419d` Mathlib cache. No object was created.

Read-only header census found 3,863 Mathlib modules in the authenticated external
cone, 3,152 missing objects; the GaussSum subcone had 2,635 modules, 1,924 missing
objects. There were no missing source files in these two cones. These are
source-header/object-presence counts, not a proof closure. The census script and
complete missing-object lists are preserved.

The recorded physical free space was 126,758,912 bytes; temporary filesystem
free space was 1,893,326,848 bytes. This was not an adequate established budget
for a full external and receiving build with fresh repeat. No broad cache
acquisition or broad build was started by this worker.

The unchanged alternate preflight ran at 01:40:57 Stockholm time and exited 1:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

The pass marker was absent. No alternate target proof ran, and no sandbox
requirement was bypassed. Runtime binary identification in the narrow probe is
not a new full runtime-tree authentication or an independent Mathlib rebuild.

## Compatibility overlays

Only the existing authenticated transformation functions were applied in an
owned disposable source diagnostic. No complete compact stage was fabricated.

- Rellich original patched tree: `bfcc493ea4ec5071682badfba06ea30c0f40c2eb`.
- Documented effective tree: `a780227cda98b7cd9fd3cde2ae50677014700aab`.
- Rellich preimage SHA-256:
  `481877b5f297a98b1c8e3d7b8efc1864d0c92f3b9f8ec43faf90f44112330f87`.
- Rellich postimage SHA-256:
  `a6bf342d868dc5708039bb79a43e87b78dfa226181efed9d76b3f8ed7aa4a536`.
- CountByIntegralChi preimage SHA-256:
  `b385ea789543a5e9e88d6676a7f732ead433c08b0f70b989b041b5c3a40d2e8f`.
- CountByIntegralChi postimage SHA-256:
  `ce6f0601095584cfae6f734305435346af5ddc296a6595276a713126562636f4`.

Wrong Rellich preimages were rejected with the intended source diagnostic. The
original manifest, upstream checkout and pins were preserved during execution.
The audit did not assert fresh target compilation or promote the historical
narrow Rellich receipt.

## Receiving ranges and signs

The contour receiver shifts to `43/48` and obtains `5/48` decay. Its deterministic
clock has the strict margin `24*(5/48)-2 = 1/2`. For `T >= 24`, `24*T` belongs to
`[T,T^2]`. Substituting `T' = T^2/24` gives the quadratic clock while retaining
the original coefficient, because `T' >= T`, `A <= exp(T) <= exp(T')`, and
`exp(-T') <= exp(-T)`.

The closed signed-character formula remains restricted to `M=18480`, an
`AllowedPrime d`, and `x >= 1`. It retains the actual logarithmic-derivative
centering, normalized vertical integral at `1/16`, complete signed occurrence
series and summability. The residue denominator `rho*(rho-1)` retains its sign;
no unsigned replacement or omitted residual is introduced.

| Actual analytic input | S1 receiving range | S2 receiving range |
|---|---|---|
| `43/48` line and `5/48` tail | `kappa >= 19/16` | `43/48 < beta < 1` |
| Closed eighth estimate | `kappa >= 9/8` | `7/8 < beta < 1` |

The selected S2 inequalities remain strict to absorb the fixed constant. An
equality endpoint needs its additional actual premises. Neither restricted
bound, nor classical APVK, proves the full small-tolerance S1/S2 suppliers.

## Recovery and evidence losses

An executor outage occurred after the completed checks. The final additional
source read failed with `exec-server transport disconnected; recovery timed out
after 45s`. This was not a compiler result. After recovery the workspace evidence
was read successfully, including the actual exit-1 scope-validation receipt and
complete traceback. The temporary external checkout and source-transform
diagnostic under `/tmp/r3-gwin-family-*` were lost; their recorded source hashes,
upstream inventory and raw receipts survived. No missing compiler log or source
tree was synthesized. Reacquisition is necessary before another live source
verification or target build.

## Smallest remaining central tasks

1. Authenticate the four known fixture successors while retaining their original
   freeze history, then rerun the unchanged literal proposition checks.
2. Provision sufficient persistent space and the complete pinned mathematical
   dependency cone, including GaussSum; separately reconstruct dependencies for
   the independent gate.
3. Complete the approved compact preparation and compatibility transport, then
   compile the exact external theorem, actual receiver and four compositions.
4. Obtain literal type/universe/binder checks, axiom and full four-channel closure
   audits, fresh repeat, and alternate-kernel results in an environment whose
   real sandbox preflight passes.

Source authentication, Python controls and a blocked import probe confer no
scientific admission. Target root checks in this Family003 audit: **zero**.
