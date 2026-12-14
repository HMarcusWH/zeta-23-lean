# Fixed-modulus character bounds: implementation and checked evidence

## Mathematical contribution

One quantitative character-cancellation ingredient is implemented by two public
theorem roots in
`Zeta23.Step4Compression.Analytic.GWIN.FixedModulusCharacterBounds`:

- `nonprincipal_character_partial_sum_le`: for a positive modulus `q`, an actual
  complex Dirichlet character `χ ≠ 1`, and every natural `N`, the norm of the
  literal sum over `Finset.Icc 1 N` is at most `q`.
- `nonprincipal_character_log_twist_le`: with the same actual character and
  `N ≥ 1`, for every real `t`, the norm of the literal sum of
  `χ(n) * exp(I * (t * log n))` over `Finset.Icc 1 N` is at most
  `q * (1 + |t| * log N)`.

The proof cancels complete character periods, reduces a prefix to a shorter
prefix by strong induction, and bounds the remaining character values by one.
It then applies discrete summation by parts. The phase difference is bounded
by the difference of its real arguments; logarithmic variation telescopes
exactly to `|t| * log N`. There is no assumed cancellation estimate or analytic
packet premise.

This is the nonprincipal ordinary-character input in the small-frequency case
of Koukoulopoulos, arXiv:1203.0596v3, Lemma 2.4, after equation (2.3).
The rough-number sieve estimate, high-frequency exponential-sum input,
logarithmic-derivative estimates, and the actual `FixedModulusAPVK` supplier
remain unproved here. See `../character_bounds_dependency.md` for the precise
published placement and remaining chain.

## Source identity and independent expectation

Checked source commit: `26ff6788d9bb4633273d751108b99ea205c688b9`.
Tree: `ae7e7ae85bfa407baf08ef6cd75de6d106665d9c`.

Candidate SHA-256:
`568d42a3552f02e3cbf6e65b22aff5289be484dd33c5917812f009f537a7db12`.

Independent literal fixture SHA-256:
`9e4fa68c4cc601130a2cfa604bca46c2943939a43fde731dbf8220c923140a61`.
The fixture was frozen in ancestor commit
`880e0f7027a5b9404e715c8a3359d185e610c841` before the candidate was authored.

The only candidate repair after the initial compile diagnostic was
`apply add_le_add_left` to `apply add_le_add le_rfl`. Both public statements
remained unchanged. The four previously qualified residue-class prime-power
roots were not edited.

## Actual successful checks

The candidate and fixture compiled successfully in `exploratory-02`, and then
again on the sealed source in `characterA`. The exact-consumer and kernel phase in
`characterContinued2` restored only the twelve matched fixture/candidate object
files from the latter run. It checked the original successful command receipts,
log hashes, source head/tree, source bytes, logical paths, and every restored
object hash before using them.

That continuation passed:

- the unchanged strict literal type, universe, binder and axiom comparators;
- the positive control and four standard negative controls;
- intended rejection of omitting nonprincipality and of a negative majorant;
- export inventory checks requiring both actual roots and both literal
  receiving terms to be theorems with serialized types and proof values;
- the pinned stock kernel's `--from-export` check, which replays declarations
  into an empty environment.

Both root axiom sets, and the entire export's axiom inventory, contain only
`Classical.choice`, `Quot.sound`, and `propext`.

The stock export is 77,658,199 bytes, SHA-256
`607785c81597996513722787c3587021bde933ecd1645dc1c11c3240fc0aaba5`.
Export took 6.554 seconds; fresh stock-kernel replay took 11.139 seconds.
The continuation retained 1,454,491 bytes of compiler objects.

A later, single closure-only replay, `closure4096`, passed the unchanged full
four-channel collector and audit at a documented `-M4096` limit. It reused the
same validated objects and did not recompile the fixture or candidate. It took
25.598 seconds and recorded peak child RSS of 3,162,120 KiB. The collector,
legacy generated driver, source snapshots, and original compiler objects were
verified unchanged before and after the replay.

The graph contains 18,460 declarations: 155,094 type edges, 265,226 value edges,
2,805 structural edges, and 115,511 instance edges. The partial-sum root reaches
14,467 declarations; the logarithmic-twist root reaches all 18,460. The graph
has no open references, has the required actual root origins, excludes all
thirteen forbidden declarations in the unchanged audit policy, and includes
these four required mathematical inputs:

- `MulChar.sum_eq_zero_of_ne_one`;
- `DirichletCharacter.norm_le_one`;
- `Finset.sum_range_by_parts`;
- `Real.norm_exp_I_mul_ofReal_sub_one_le`.

The raw graph is 12,681,730 bytes, SHA-256
`9e968367df340014180350aa22cdb2273297ea960a341636ec72ec3276ec9eba`.
Its 1,238,834-byte gzip was decompressed and verified against the raw bytes.

## Failed and incomplete phases remain separate

| Tag | Observed outcome |
| --- | --- |
| `exploratory-01` | Fixture passed; candidate had the one additive-monotonicity API error, subsequently repaired. |
| `characterA` | Fresh sealed-source fixture and candidate compiled; standard controls passed; a legacy generated negative-control import raised Lean `memory_exception`, exit `-6`, under `-M2048`. |
| `characterA2` | Fixture passed; unchanged candidate process was killed with exit `-9` after 180.1509 seconds, empty log, before the 360-second watchdog. Cause is unestablished. New generated wrappers were not reached. |
| `characterContinued` | Validated retained objects; positive control exposed the need for normal and meta Lean imports together. Comparator bodies and mathematical source were not changed. |
| `characterContinued2` | Strict exact checks and named fresh kernel passed; unchanged full-private closure frontend raised Lean `memory_exception`, exit `-6`, under `-M3072`, after 3.982 seconds. |
| `closure4096` | One unchanged closure-only replay passed all four channels at `-M4096`, with a 240-second bound and one-second RSS/HWM sampling. It reused validated objects and made no new candidate-compilation or repeat claim. |

The generated consumer/control wrappers now use normal public Lean imports plus
meta Lean imports, and paired public/direct `import all` directives for the
candidate and literal fixture. Their checker and literal body bytes are
preserved and hash-bound. The full closure driver and `Step4Closure.lean` remain
unchanged; no exported axiom surface is substituted for the required graph.

The result is a source-bound composition of successful compilation, exact
checks, full four-channel closure, and named fresh-kernel phases. It is not a
new candidate compilation in either continuation. The earlier failed result
files remain unchanged. Fresh qualification repeat, alternate checking, and
independent dependency rebuilding are `NOT_RUN`. The driver rejects treating a retained
object continuation as a fresh compilation repeat, and the actual rejection
control is retained.

`proof_acceptance=false`; `independent_supplier_admitted=false`.
No APVK, RH, C1, Step 4, or original GWIN-unit admission is asserted.

## Evidence locations

- Small final results and logs:
  `/tmp/r3-gwin-followup/character-results/characterContinued2`.
- Raw export and objects:
  `/dev/shm/r3-gwin-followup/character-evidence/characterContinued2`.
- Successful closure-only receipts and compressed graph:
  `/tmp/r3-gwin-followup/character-results/closure4096`.
- Successful raw closure graph and driver objects:
  `/dev/shm/r3-gwin-followup/character-evidence/closure4096`.
- All earlier attempts use sibling tag directories under those two roots.
- Current composite machine summary: `character_bounds_composite_qualification.json`
  beside this file. The earlier `character_bounds_qualification_summary.json`
  remains the phase-specific `characterContinued2` summary.
- Narrow driver: `qualify_character_bounds.py` beside this file.
- Fresh normal/optimized analytic controls: `control-suites`, 25 tests each.
- Runtime authentication:
  `/workspace/scratch/db99f545cc66/work/runtime-recheck-after-recovery`.
- Full authenticated cache bindings and relocation receipts:
  `/tmp/r3-gwin-followup/cache-evidence/extract-01` and `relocation-01`.

The continuation result binds all cache receipt and compressed inventory hashes.
The 53,859 cached artifacts were authenticated and revalidated; this is not an
independent build of their sources.
