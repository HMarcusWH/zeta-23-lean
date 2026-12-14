# R3-08 follow-up — character cancellation, provenance, and replay

**Research handback · 10 December 2026**  
**Checked mathematical source:** `26ff6788d9bb4633273d751108b99ea205c688b9`  
**Final tooling/delivery source:** `44b852c0def81f357ecfa586d483370e92616cde`  
**Status:** proposed supplemental results; no original campaign-unit or scientific admission.

## 1. Outcome and accounting

This follow-up establishes two new Lean theorem roots for actual nonprincipal
Dirichlet characters. Their exact statements, binders, universes, allowed axioms,
complete four-channel dependency closures, and named fresh stock-kernel exports
have passed. The proofs implement one quantitative character-cancellation
contribution. They do not prove `FixedModulusAPVK`.

The authenticated successor-provenance proposal for the four historical Gamma
repairs is implemented and validated. It retains all original freeze bytes and
does not replace the central acceptance policy. Family003 has authenticated
source restoration and an exact fixture-first build schedule; its actual
execution status is reported separately below.

| Work item | Result |
| --- | --- |
| Canonical four-root `ResidueClassPrimePower` at `95054745` | Preserved byte for byte; previous receipts retain their original scope |
| Concurrent `PrimePowerProgressions` at `bd979d45` | Preserved as equivalent alternative evidence; no receipt transfer |
| New actual-character estimates | Two roots; exact checks, four-channel closure, fresh named stock-kernel replay passed |
| Full `FixedModulusAPVK` | Open; no axiom or equivalent progression-estimate premise introduced |
| Four historical Gamma fixture repairs | Isolated exact-transformation proposal validated; central adoption not claimed |
| Six unique Family003 targets | `**0/6 checked**; first required source hit the declared watchdog after complete cache restoration` |
| Reusable narrow-cache and named-export procedure | `Implemented; final driver passed an end-to-end guarded smoke, including authenticated-cache use` |
| Original frozen campaign units discharged | **0** |

The prior four roots are not counted again. The two new roots are not counted as
two independent analytical breakthroughs. No result here admits RH, Step 4, C1,
an arithmetic supplier, or arbitrarily small S1/S2 tolerances.

## 2. New mathematical result

The new module is
`Zeta23.Step4Compression.Analytic.GWIN.FixedModulusCharacterBounds`.

For every positive natural modulus `q`, every actual complex Dirichlet character
`χ` modulo `q` with `χ ≠ 1`, and every natural `N`, the first theorem proves

\[
\left|\sum_{n=1}^{N}\chi(n)\right|\le q.
\]

The second theorem proves, for the same character, every `N ≥ 1`, and every real
`t`,

\[
\left|\sum_{n=1}^{N}\chi(n)\exp(i t\log n)\right|
\le q\bigl(1+|t|\log N\bigr).
\]

The public roots are:

- `Zeta23.Step4Compression.Analytic.GWIN.nonprincipal_character_partial_sum_le`
- `Zeta23.Step4Compression.Analytic.GWIN.nonprincipal_character_log_twist_le`

These are statements about the literal finite sums over `Finset.Icc 1 N`. The
premises contain an actual character and its nonprincipality, rather than an
assumed cancellation estimate. The constant is explicitly one. Positivity of
`q` is an explicit binder; the proof constructs `NeZero q` internally. The first
root includes the empty sum at `N = 0`. The twisted root handles `N = 1`, where
the variation sum is empty. Nonprincipality is vacuous at modulus one, and modulus
zero is excluded explicitly.

### Proof construction

A complete character period sums to zero. The proof enumerates that period by
natural casts into `ZMod q`, then uses periodicity and strong induction to remove
complete blocks. Character values have norm at most one, so the remaining prefix
has norm at most `q`.

For the logarithmic twist, put `A(m) = ∑_{n=1}^m χ(n)` and
`f(n) = exp(i t log n)`. Finite summation by parts expresses the twisted sum as
an endpoint term plus the sum of successive phase differences multiplied by
prefix sums. The endpoint phase has norm one. The bound

\[
|e^{iu}-e^{iv}|\le |u-v|
\]

and monotonicity of the logarithm bound the total variation by
`|t| log N`. Combining this with `|A(m)| ≤ q` gives the displayed inequality.
The implementation does not require analytic continuation or a prime-number
theorem.

The complete dependency audit actually contains the four designated inputs:
`MulChar.sum_eq_zero_of_ne_one`, `DirichletCharacter.norm_le_one`,
`Finset.sum_range_by_parts`, and `Real.norm_exp_I_mul_ofReal_sub_one_le`.

## 3. APVK comparison and the remaining mathematical gap

[Koukoulopoulos, Theorem 1.1](https://arxiv.org/pdf/1203.0596v3) directly estimates
the von Mangoldt sum in reduced residue classes with the Vinogradov–Korobov rate
when `q ≤ (log x)^A`. Fixing a positive `q` makes that range eventual, for example
with `A = 1`. The new proof supplies the nonprincipal ordinary-character
partial-summation input in the small-frequency case of Lemma 2.4. It does not
prove that lemma's rough-number sieve estimate or its high-frequency input.

[Thorner–Zaman, Corollary 1.4](https://arxiv.org/pdf/2108.10878v2) gives a prime-only
logarithmic sum for `q ≥ 2`, `x ≥ q^12`, retaining an exceptional-character term.
At fixed `q`, the additional fixed-power error and the contribution from a fixed
exceptional zero below one can be absorbed into an eventual VK error. The
canonical residue-class prime-power correction then handles the change from
prime-only sums to the von Mangoldt sum. Its zero-free, density, and explicit
formula inputs remain substantive formal work. Modulus one needs its separate
untwisted case.

These comparisons identify where the implemented proof fits; neither published
theorem has been installed as an assumption or treated as a kernel-checked
supplier. The supporting review in the evidence distinguishes source reasoning
from compiler receipts.

The literal target still requires constants `C > 0` and `c > 0`, chosen before
the reduced residue class, such that eventually

\[
\left|\sum_{\substack{1\le n\le\lfloor x\rfloor\\n\equiv a\pmod q}}
\Lambda(n)-\frac{x}{\varphi(q)}\right|
\le Cx\exp\!\left(-c\frac{(\log x)^{3/5}}
{(\log\log x)^{1/5}}\right).
\]

Fixing `q` legitimately allows constants to depend on that modulus and removes
the need for a uniform estimate over growing moduli. It does not bound the
frequency variable `t`. The new estimate grows linearly in `|t|`, so it cannot
supply the missing high-frequency cancellation. A finite maximum over the
characters modulo `q` does not repair that obstruction.

The high-frequency obligation includes Koukoulopoulos's Lemma 2.3 estimate

\[
\left|\sum_{N<n\le 2N}(n+u)^{it}\right|
\ll N\exp\!\left(-\frac{(\log N)^3}{66852(\log|t|)^2}\right),
\qquad 0\le u\le1,\quad 2\le N\le t^2.
\]

This estimate, the sieve/rough-character machinery, and the subsequent
quantitative truncated-L-function and inversion steps remain unproved here.
On the prime-only route, the corresponding missing obligation is the
quantitative analytic package behind that prime-counting theorem. No hypothesis
equivalent to either missing package has been added.

## 4. Exact source and actual qualification

The independent literal fixture was committed first at
`880e0f7027a5b9404e715c8a3359d185e610c841`, directly after the canonical proposed
interface. The candidate did not exist at that freeze. Its two propositions were
fixed before candidate authoring.

| Identity | Value |
| --- | --- |
| Checked source commit | `26ff6788d9bb4633273d751108b99ea205c688b9` |
| Checked source tree | `ae7e7ae85bfa407baf08ef6cd75de6d106665d9c` |
| Candidate SHA-256 | `568d42a3552f02e3cbf6e65b22aff5289be484dd33c5917812f009f537a7db12` |
| Literal fixture SHA-256 | `9e4fa68c4cc601130a2cfa604bca46c2943939a43fde731dbf8220c923140a61` |
| Lean | `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The candidate and fixture compiled successfully on the sealed source in
`characterA`. Later phases revalidated the successful compilation receipts,
source head/tree, source bytes, logical paths, and all twelve original compiler
outputs before restoring them. This is a source-bound composition of successful
checks, not a new candidate compilation in each continuation.

`characterContinued2` passed the unchanged strict exact-type, universe, binder,
and axiom comparisons. The positive control and four generic negative controls
behaved as required. Omitting nonprincipality and substituting a negative
majorant were also rejected by their intended checks.

Both actual theorem roots and both literal receiving theorems occur in the
named export as theorems with serialized types and proof values. The pinned
stock checker accepted that export in an empty environment. The export is
**77,658,199 bytes**, SHA-256
`607785c81597996513722787c3587021bde933ecd1645dc1c11c3240fc0aaba5`.
Export took 6.554 seconds; fresh stock-kernel replay took 11.139 seconds.
The axiom inventory contains only `Classical.choice`, `Quot.sound`, and `propext`.

### Complete dependency closure

The unchanged full-body closure collector succeeded in the separate
`closure4096` continuation. It used the authenticated retained objects, one
compiler process, an explicit `-M4096` limit, and a 240-second watchdog. It
finished in **25.598 seconds**, with peak sampled RSS **3,162,120 KiB**.

| Closure channel | Edges |
| --- | ---: |
| Type references | 155,094 |
| Proof/value references | 265,226 |
| Structural references | 2,805 |
| Instance references | 115,511 |

The union has **18,460 declarations**. The first root reaches 14,467; the twisted
root reaches 18,460. The graph is 12,681,730 bytes, SHA-256
`9e968367df340014180350aa22cdb2273297ea960a341636ec72ec3276ec9eba`.
The audit admits only the new candidate as a project-origin module, requires the
four genuine mathematical dependencies, and excludes the configured forbidden
inputs, including `sorryAx`, compiler-trust shortcuts, and the historical
arithmetic suppliers. Family003, Gamma selectors, and contour receivers are not
dependencies of this proof.

### Preserved failed observations and scope limits

The earlier actual failures remain in the evidence: one repaired local Lean API
error; a `-M2048` negative-control import memory exception; a later candidate
process killed before its watchdog with unestablished cause; one generated
wrapper visibility error; and the `-M3072` full-closure memory exception.
The last failure was resolved by the single documented `-M4096` closure-only
run. None is rewritten as a success or counted as an intended negative control.

Only newly generated comparison/control headers were adapted to Lean's module
format; literal propositions and central comparator bodies remained unchanged.
The full closure driver and collector retained their original legacy import
mode. Disabling imported environment extensions would omit information needed
for class-instance dependency discovery and was not used as a closure shortcut.

An independent repeat, an independent dependency rebuild, and an alternate
kernel check are **NOT_RUN**. The checked mathematical source remains the commit
above; a later tooling-only commit does not acquire a blanket mathematical
qualification receipt.

## 5. Historical Gamma fixture provenance

The proposal authenticates five fixture files: four repaired fixtures and one
unchanged control. It validates five exact ordered transitions across the four
repairs and preserves seven original routes.

| Fixture | Recorded succession |
| --- | --- |
| Weighted | `6b2e219…` then `46e3063…` |
| GammaSuccessor | `6b2e219…` |
| GammaOriginal | `6b2e219…` |
| Rebase | `ad5f590…` |
| AdditionalWeighted | Original freeze, unchanged control |

The implementation preserves original snapshots and every published postimage.
It checks typed Git commit/tree/blob identities, ancestry, exact path history,
ordered replacements, nine protected central policy files, and four protected
candidate modules. Unexpected intermediate repairs, even if later reverted,
cannot be silently accepted.

All **33 controls passed under normal Python and under `python -O`**. Those are
33 distinct controls exercised in two modes. They include altered preimages or
postimages, wrong history/order, symlinks, source/policy changes, and injected
approval claims. The unchanged central original-Gamma guard was run separately
and still rejected the historical freeze mismatch. This is an isolated validated
successor-provenance proposal, explicitly **PROPOSED_NOT_ADOPTED**. It is not a
Gamma proof qualification or permission to replace the original freeze bytes.

## 6. Family003 restoration and actual status

`The complete pinned cache, including all thirteen GaussSum artifacts and the
Mathlib umbrella, is restored. The union covers **9,031 official archives,
117,403 retained artifacts, and 6,438,100,357 bytes**. All three binding groups
passed byte revalidation before the actual source build. A declared storage
reserve stopped the first additional extraction after 4,091 archives; verified
owned-file relocation and a separate 797-archive completion resolved that
storage obstacle. Its original `INCOMPLETE` receipt is preserved.

The first actual fixture dependency was the unchanged
`Zeta23Arithmetic.Lib.General.LinearAlgebra.Base`, with literal `import Mathlib`.
It ran with one compiler process, `-M4096`, and the declared 300-second watchdog.
The watchdog stopped it after **300.747928 seconds**, exit **-9**, with
`timeout=true`, an empty compiler log, and no output object. Maximum sampled RSS
was **3,308,531,712 bytes**, confirmed from 151 retained samples. Neither literal
fixture nor any target-root check was reached: **all six remain NOT_RUN**.

This is an observed bounded frontend-build timeout. It is not diagnosed as an
OS OOM, a missing import, a mathematical counterexample, or a rejected theorem.
The earlier GaussSum-only `-M1024` probe separately reached an explicit Lean
memory exception; those two outcomes are not conflated. The authenticated
canonical assembly retains legacy private imports. No module-setup override,
source-header replacement, skipped predecessor, or guard bypass was used.`

The exact projected receiver source contains 1,198 project modules. The external
cone contains 2,943 modules: 2,924 OAI, four PrimeNumberTheoremAnd, and fifteen
RellichKondrachov. The authenticated pinned transports and the full 54-file
Rellich postimage are retained. The source projection is explicitly distinct
from execution of the canonical full preparer.

The original nonvanishing theorem's own dependency cone already requires all
2,943 external builds. Its literal expectation adds 72 project dependencies,
including the bulk Mathlib import. The six-root schedule has 4,150 ordered
steps: 72 fixture dependencies, two literal fixtures, 2,943 external sources,
1,126 remaining receiver sources, the composition, and six checks/controls.
No existing source-specific compiled cache was found in the searched workspace,
temporary, or shared-memory locations.

The six unique targets remain:

1. `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`
2. `Zeta23Arithmetic.Research.Step4Compression.Continuation.primeError_power_tail_of_seven_eighths`
3. `Step4Family003.linear_selector`
4. `Step4Family003.quadratic_selector`
5. `Step4Family003.closed_populations`
6. `Step4Family003.restricted_populations`

The original nonvanishing proposition, fixture, and receiver retain the complete
exception:

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
  (7 / 8 : ℝ) < s.re →
  ¬ (χ = 1 ∧ s = 1) →
  _root_.DirichletCharacter.LFunction χ s ≠ 0
```

The principal-character exception is also the subject of its own designated
negative control. A receiver overlap is not counted as a seventh target. The
`5/48` tail, `24*T` and `T^2` schedules, and original population restrictions
remain unchanged.

## 7. Reusable cache and named-export procedure

The handback includes `narrow_cache.py`, `CACHE.md`, `fresh_export_replay.py`, and
`REPLAY.md`. These accept explicit operator-selected paths and pinned identities.
They do not require this worker's absolute workspace paths.

Cache acquisition verifies the Mathlib revision and package revisions, uses the
official pinned cache executable with explicit `LEAN_SRC_PATH`, and downloads
only the requested transitive module cone. Extraction uses the authenticated
`leantar`, validates existing overlaps byte for byte, and can reuse read-only
peer files only after comparison with freshly unpacked bytes. It records
compressed-archive and extracted-object bindings and omits native build outputs
that the replay does not consume. A separate verification command rehashes the
recorded object population. This is authenticated cache use, not an independent
source rebuild.

The replay tool verifies a supplied earlier fixture-freeze commit, checks that
the fixture bytes remain identical and the candidate file was absent at that
commit, compiles that fixture first, checks the unchanged central comparator and its
controls, exports all four dependency channels, verifies required and forbidden
origins, and constructs literally stated receiving theorems from the named
actual roots. Its export inventory verifies the presence of theorem type and
proof-value records. The official stock kernel, rather than that inventory,
performs proof verification.

Generated comparison consumers use the tested module-aware headers. The legacy
full-body closure import mode remains unchanged. Ordinary compilation defaults
to `-M2048`; `--closure-memory-mb` is an explicit operator choice affecting only
the closure command. The tool never silently escalates it. A new stage or an
exact matching ownership record is required, and only owned generated outputs
can be cleared.

`The final portable driver, SHA-256
`6466da74c134ff03b5e90c29e4106423a1ed541951466a391c254c6d5054042f`,
passed its guarded smoke with all fifteen commands successful or intentionally
rejected as required. It revalidated 53,859 cached artifacts, preserved all seven
generated wrapper bodies, passed five intended negative controls, checked the
exact trivial root, exported its complete closure, and replayed the actual and
literal receiving theorems in the fresh stock kernel. That 916-byte export has
no axioms; SHA-256
`523ea646d8a193f3aebf93572207a902997730f5ee5be70c9c10b086728cd797`.

This was a test of the final orchestration using `Smoke.identity`. The actual
character-bound checks are the separate source-bound phases in Section 4.
The portable CLI applies to a supplied independent fixture without project
imports and candidate files absent at the earlier freeze. Family003 continues
to require its existing source-specific qualifier.`

For a central replay, use the complete commands in `CACHE.md` and `REPLAY.md`,
supply the source/fixture/runtime/cache identities from this handback, and retain
the resulting source, object, graph, export, and log hashes. A cache receipt or a
successful trivial tool smoke test never substitutes for the requested theorem's
actual proof replay.

## 8. Delivery and integration boundaries

The source patch and Git bundle preserve the fixture-before-candidate history.
The bundle is the preferred integration artifact when that history is material;
a flattened patch alone cannot reconstruct an independent freeze chronology.
The package also retains the concurrent alternative source snapshots and their
authenticated identities without assigning canonical receipts to them.

The evidence archive contains the actual successful and failed command receipts,
the new named export and complete dependency graph in verified compressed form,
source and runtime identities, Gamma proposal/control evidence, Family003
restoration/execution evidence, and reusable tools. It does not include a second
copy of the complete runtime or compiled Mathlib cache.

`The patch is relative to the selected canonical commit `95054745`; the
history-preserving bundle includes the canonical freeze and implementation plus
this follow-up, with prerequisite `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
There are 22 added paths since the selected canonical implementation. The final
source differs from checked mathematical head `26ff6788` only in three tooling
files: the portable driver and its replay/cache documentation. The mathematical
source and literal fixture bytes remain identical.

The final Gamma proposal was also validated against delivery head `44b852c0`;
its proof and admission flags remain false. Earlier source-bound receipts retain
their original heads and are included as historical evidence.

The accompanying delivery receipt records the actual uploaded file identities,
checksums, and destination checks. Central's existing `arithmetic audit` folder
is the designated handback destination. No PR or main-branch source was changed.
At the last read, PR #333 remained draft/open at
`3dc7023b9ba36c191204914470ff7b6e2a8484ba`; its eleven paper-verification jobs,
including Family003, were queued. No hosted qualification pass is inferred.`

Classical APVK, Family003 nonvanishing, historical Gamma selector provenance,
and restricted contour bounds remain separate logical routes. The two new
character estimates consume none of the other three routes. Their completed
kernel checks do not change any original premise, tolerance, population, or
scientific admission status.
