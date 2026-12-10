from pathlib import Path
import hashlib, json, re, subprocess, tarfile, time

ROOT = Path('/workspace/scratch/cc4fc96d5454')
EVID = ROOT / 'work/followup/verification'
REPO = ROOT / 'repo'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda name: json.loads((EVID / name).read_text())
prefix = 'Zeta23.Step4Compression.Weighted.S2.'
source = {}
for short in ['EndpointResidueControl', 'BoundaryCesaro', 'BoundaryFrequencyPSD',
              'ActualBoundaryFrequency', 'LogTailBound', 'SignedBoundaryTail']:
    p = REPO / ('Zeta23/Step4Compression/Weighted/S2/' + short + '.lean')
    source[short] = {'path': str(p.relative_to(REPO)), 'bytes': p.stat().st_size,
                     'sha256': sha(p), 'content_git_blob': subprocess.check_output(
                         ['git', 'hash-object', str(p)], cwd=REPO, text=True).strip()}
records = {}
for p in sorted(EVID.glob('*.json')):
    try:
        value = json.loads(p.read_text())
    except Exception:
        continue
    if isinstance(value, dict) and 'argv' in value and 'exit_code' in value:
        records[p.name] = value
objects = load('successful-owned-objects.json')
with tarfile.open(objects['archive'], 'r:gz') as archive:
    members = {m.name: m for m in archive.getmembers() if m.isfile()}
    assert set(members) == set(objects['items'])
    for relative, expected in objects['items'].items():
        stream = archive.extractfile(members[relative])
        digest = hashlib.sha256()
        total = 0
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
            total += len(chunk)
        assert total == expected['bytes'] and digest.hexdigest() == expected['sha256']
assert sha(Path(objects['archive'])) == objects['archive_sha256']
actual = {
    'R3-07.F01': ('actual_boundary_cesaro', 'ActualBoundaryFrequency', 'NOT_RUN_ACTUAL_PROJECT_CONE'),
    'R3-07.F02': ('actual_boundary_frequency_posSemidef', 'ActualBoundaryFrequency', 'NOT_RUN_ACTUAL_PROJECT_CONE'),
    'R3-07.F03': ('entireL_boundary_tail_le_explicit', 'SignedBoundaryTail', 'NOT_RUN_ACTUAL_PROJECT_CONE'),
    'R3-07.F04': ('signed_boundary_tail_le_explicit', 'SignedBoundaryTail', 'NOT_RUN_ACTUAL_PROJECT_CONE'),
    'R3-07.F05': ('log_tail_step', 'LogTailBound', 'NOT_RUN_AFTER_FIXTURE_RESOURCE_KILL'),
    'R3-07.F06': ('log_tail_partial', 'LogTailBound', 'NOT_RUN_AFTER_FIXTURE_RESOURCE_KILL'),
}
root_rows = {}
for identifier, (name, module, status) in actual.items():
    root_rows[identifier] = {
        'root': prefix + name, 'module': prefix + module,
        'source_identity': source[module], 'candidate': status,
        'fixture': 'RESOURCE_KILL_SIGNAL_9' if identifier in ['R3-07.F05', 'R3-07.F06']
                   else 'NOT_RUN_PROJECT_CONE',
        'fixture_provenance': 'RETROSPECTIVE_TO_PROTOTYPE_NOT_INDEPENDENT' if identifier in
            ['R3-07.F05', 'R3-07.F06'] else 'PROSPECTIVE_WITH_RECORDED_SUCCESSORS',
        'exact_type_binders_universes': 'NOT_RUN', 'axioms': 'NOT_RUN',
        'four_channel_closure': 'NOT_RUN', 'fresh_repeat': 'NOT_RUN',
        'independent_dependency_rebuild': 'NOT_RUN', 'alternate_checker': 'NOT_RUN',
        'proof_acceptance': False, 'original_unit_discharge': []}
cesaro = re.findall(r'^(?:@\[simp\] )?theorem (\w+)',
                   (REPO / source['BoundaryCesaro']['path']).read_text(), re.M)
phases = {
    'schema': 'R3_S2_FOLLOWUP_VERIFICATION_V1',
    'timestamp_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
    'source_head_at_finalization': subprocess.check_output(['git', 'rev-parse', 'HEAD'],
        cwd=REPO, text=True).strip(),
    'source_identity_rule': 'All compilation evidence binds exact source SHA-256 and logical module. '
        'The final source commit may be made later by parent; no prototype-to-canonical transfer.',
    'source_inventory': source,
    'runtime': load('runtime-live-validation.json'),
    'generic_r2': load('generic-exact-axiom-result.json'),
    'generic_r2_source': source['EndpointResidueControl'],
    'canonical_cesaro': {'status': 'PASS_FRESH_CANONICAL_ELABORATION',
        'theorem_count': len(cesaro), 'theorems': [prefix + 'BoundaryCesaro.' + n for n in cesaro],
        'compile': load('canonical-cesaro-02.json'),
        'dedicated_literal_fixture': 'NOT_PROVIDED_FOR_ANCILLARY_HELPERS',
        'axiom_inspection': 'NOT_RUN', 'four_channel_closure': 'NOT_RUN',
        'independent_dependency_rebuild': 'NOT_RUN', 'alternate_checker': 'NOT_RUN'},
    'canonical_psd': {'status': 'RESOURCE_BLOCKED_FINAL_SOURCE_UNVERIFIED',
        'last_diagnostic_source': load('canonical-psd-03.json'),
        'final_attempt': load('canonical-psd-04.json'),
        'note': 'The final two reported proof repairs were not verified before the paging timeout.'},
    'isolated_tail_prototype': {'status': 'PASS_ISOLATED_ELABORATION_ONLY',
        'compile': load('prototype-tail-04.json'),
        'roots': ['R3S2TailCheck.log_tail_step', 'R3S2TailCheck.log_tail_partial'],
        'canonical_receipt_transfer': False, 'axiom_inspection': 'NOT_RUN'},
    'proposed_roots': root_rows,
    'dependency_preparation': {'fresh_mathlib_dependencies': 30,
        'generic_cone_modules': 2060, 'psd_cone_modules': 2832,
        'actual_project_cone_modules': 1196, 'unmaterialized_actual_modules': 1150,
        'mode': 'Recorded reused cache plus 30 fresh missing dependency modules; NOT an independent rebuild'},
    'original_semantic_s2_controls': 'NOT_RUN',
    'comparator_controls': 'PASS_POSITIVE_AND_FOUR_INTENDED_NEGATIVE_REJECTIONS',
    'comparator_classification_correction': 'Initial task runner compared manifest string nonzero to integer1. '
        'Original raw record retained; unchanged qualifier.check_command_result revalidated the same logs. '
        'No control was rerun or weakened to manufacture a pass.',
    'successful_objects': {**objects, 'archive_roundtrip_verified_at_finalization': True},
    'source_snapshots': load('source-snapshot-inventory.json'),
    'command_records': records,
    'strict_composed_driver_execution': 'NOT_RUN', 'four_channel_closure': 'NOT_RUN',
    'fresh_stock_repeat': 'NOT_RUN', 'independent_dependency_rebuild': 'NOT_RUN',
    'alternate_checker': 'NOT_RUN', 'scientific_admission': False,
    'independent_supplier_admitted': False, 'full_qualification': False,
    'claim_status': ['RH_OPEN', 'C1_OPEN', 'STEP4_OPEN', 'S2.04_OPEN'],
    'active_verifier_commands_at_handback': []}
(EVID / 'PHASES.json').write_text(json.dumps(phases, indent=2) + '\n')
summary = f'''# R3-07 follow-up verification handback

**Fourteen new generic Cesaro theorem declarations compile on the pinned runtime. The two existing generic endpoint roots now pass exact type, universe, binder and axiom checks after a one-line repair. The final PSD source, actual arithmetic bridges and promoted tail source are not qualified. S2.04 remains open.**

No source registry, original semantic contract, main/PR333 branch, calibration, admission state or toolchain pin was changed by this verifier. All runs used task-owned output paths and read-only peer inputs. Source edits were made by the parent or mathematical agents and were captured by exact pre/post hashes.

## Checked scope

| Source or scope | Observed result | Limits |
| --- | --- | --- |
| `EndpointResidueControl` | Fresh original independent fixture, repaired candidate, two exact comparisons, allowed axioms, positive comparator and all four comparator negative controls PASS | Narrow validation; composed driver, closure, fresh repeat, independent dependency rebuild and alternate checker NOT_RUN |
| `BoundaryCesaro` | All {len(cesaro)} declared theorems compile at canonical logical module path in 2.93s | Ancillary generic analytic results; no actual prime/residue theorem. Dedicated fixture/axiom/closure/alternate qualification not completed |
| `BoundaryFrequencyPSD` | Earlier passes reached concrete proof diagnostics, reduced to two finite-sum repairs; final source attempt timed out after180s | The final two repairs are not verified; no successful canonical object |
| Isolated `LogTailCheck` | Both elementary logarithmic tail proof bodies compile in3.98s | Prototype only, with different declaration origin; not transferred to canonical source |
| `LogTailBound` | Retrospective fixture attempt ended signal−9 after151s, empty log | Candidate and named-export consumer NOT_RUN after the fixture failed; the fixture itself is expressly retrospective, not prospectively independent |
| `ActualBoundaryFrequency` | Actual four-premise/type structure retained in source; authentic fixture successors recorded by parent | Neither actual target compiled; full source import cone contains1,196 project modules |
| `SignedBoundaryTail` | Explicit actual tail source and prospective literal expectations supplied | Neither actual tail target compiled; isolated elementary algebra does not qualify them |

The source-bound statuses for all six proposed follow-up roots appear in `PHASES.json`. The original semantic S2 controls (WrongExponent, MissingAvoidance, MovingPrime and ReversedViolation) remain NOT_RUN. They must not be confused with the four comparator implementation controls that passed here.

## Exact source identities

| Canonical module basename | SHA-256 |
| --- | --- |
''' + ''.join(f'| `{name}` | `{row["sha256"]}` |\n' for name, row in source.items()) + f'''
These are content identities at handback. The parent may commit these exact bytes afterward; no receipt is transferred to changed bytes or a renamed module. Scratch successes do not qualify canonical promotions.

## Generic endpoint repair and comparison

The unchanged source first reached a real Lean error at line91: `add_le_add_left hseries _` produced the summands in the opposite order from the goal. The parent replaced that step by an explicit `simpa only [add_comm]` application. The original source SHA-256 was `9ad1aadeb469de3eca50ec0005b12ae4f64ba9123886dd643e805efdbe690ef7`; its exact failed preimage and raw diagnostic remain retained. The mathematical statement and original fixture bytes were unchanged.

The unchanged original generic fixture SHA-256 is `7a8dca54ccff8001a43c132920e005bccf82c72c425048d2166061e72cd4ea70`. Both roots passed the existing rigid comparator's proposition, universe-arity and binder-signature tests. Their transitive axiom printouts contain exactly `Classical.choice`, `Quot.sound` and `propext`. This does not constitute a four-channel dependency audit or independent dependency rebuild.

The small task-owned queue initially misclassified the first valid negative result because its manifest used the string `nonzero`, while the queue compared directly with integer1. The raw mistaken classification is preserved. The unchanged current qualifier's `check_command_result` revalidated the actual exit1 and exact required diagnostic; no failed control was replaced, no expected marker changed and no control was rerun to conceal that bookkeeping defect. The remaining controls and final consumer then passed through the same unchanged classifier.

## Canonical Cesaro result

The canonical `BoundaryCesaro` source freshly compiled with Lean4.35.0 using one worker and a4GiB cap. It includes elementary wave means, exact off-frequency decay, termwise integration for the absolutely summable frequency series, Cesaro coefficient extraction and vanishing-error Cesaro lemmas. Its successful object SHA-256 is `0e754ed5c14b0bdb5cee3a467e58107c56ee6b9f80300a5e60af9a2a07f88409`.

The earlier scratch proof exposed six repairable tactic/API errors. Those exact failed bytes were reconstructed from the six explicit edits and verified against the originally recorded SHA-256 before preservation. A later scratch run stalled under paging. The first canonical run then gave an explicit3GiB Lean memory-cap abort, resolving that ambiguity. With available memory recovered, the same canonical bytes compiled successfully at4GiB. Only unused-simp/deprecation warnings remain. These warnings do not replace the missing dedicated axiom or full qualification phases.

## PSD and tail boundary of evidence

The last PSD source with an actual diagnostic had two failures: conjugation had unfolded to `starRingEnd`, and a sum of functions needed `Finset.sum_fn`. The mathematical agent repaired these in final source `{source['BoundaryFrequencyPSD']['sha256']}`. Its ensuing run used only7.50s user CPU but62.25s system CPU and327,849 major page faults, peaking at1.64GB resident memory before the180s timeout. The log was empty. This is a resource block, not a proof rejection; it is also not a successful check of the final repairs.

The final canonical tail fixture failed by signal−9 after151.16s, with3.72s user CPU,53.57s system CPU,212,482 major page faults and0.80GB peak resident memory. The log was empty. The direct cause of the signal is not proved by the log; severe paging pressure was observed. Fixture-first ordering prevented candidate or consumer execution. The successful scratch elementary proofs remain separately identified as prototype evidence.

Actual arithmetic targets import the original continuation context. Its census contains1,196 project modules, of which1,150 were not materialized in this sparse checkout, plus185 external imports. No broad build or source-policy workaround was attempted. The retained `SevenEighthsNonvanishing` premise and the distinction between the restricted endpoint and S2.04 are mathematical source obligations, not discharged by the generic support compilation.

## Runtime and dependency preparation

The unchanged current qualifier freshly revalidated the previously authenticated official Lean4.35.0 runtime in10.40s. The receipt and12,770-member ledger retain their original SHA-256 identities, recorded in `runtime-live-validation.json` and the preceding handback. This is runtime authentication, not theorem acceptance.

The corrected generic cone had2,060 modules. Existing caches supplied all except Tannery; Tannery was freshly compiled successfully. The expanded Cesaro/matrix cone had2,832 modules and29 further missing dependencies; all29 compiled sequentially. In total30 Mathlib dependency modules were freshly compiled. Reused object and source inputs were hash-recorded. This mixed cache recovery is not an independent rebuilding of the dependency cone.

No peer files or caches were modified. Shared disk/RAM availability fluctuated sharply during other work. Task-owned raw inventories were losslessly compressed and an obsolete naive census already present byte-for-byte in the previous delivery ZIP was removed to preserve space; `storage-preservation.json` identifies every byte-preserving operation. No hidden deletion or unrecorded missing evidence is claimed away.

## Retention and unfinished gates

`successful-owned-objects.tar.gz` contains194 successfully produced files and was checked member-by-member against its manifest at finalization. Its size is8,513,905bytes. Every successful object was admitted to that archive only after matching the source-bound command receipt. It includes the30 fresh dependencies and successful fixture/candidate/consumer objects. It contains no successful PSD or canonical tail object because none was produced.

All54 recorded compiler command inputs have retained exact source snapshots whose hashes match their receipts. Commands, exits, timing, resources, logs and pre/post source hashes are in `PHASES.json` and the adjacent raw files. The archive is preferred over the older partial object checkpoints, which are superseded and need not be duplicated in the new delivery.

Four-channel closure, fresh stock repetition, independent dependency rebuilding, actual alternate checking, the full composed driver and scientific admission remain NOT_RUN. Compilation stopped after the requested bounded attempts. No verifier command is intentionally left running. No original supplier, RH, C1 or Step4 claim is promoted.
'''
(EVID / 'VERIFICATION_SUMMARY.md').write_text(summary)
status = load('FOLLOWUP_STATUS.json')
status.update(canonical_tail_fixture='RESOURCE_KILL_SIGNAL_9',
              canonical_tail_candidate='NOT_RUN_AFTER_FIXTURE_RESOURCE_KILL',
              canonical_psd='RESOURCE_BLOCKED_TIMEOUT_180S_FINAL_REPAIRS_UNVERIFIED',
              active_verifier_commands_at_handback=[])
(EVID / 'FOLLOWUP_STATUS.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps({'phases': str(EVID/'PHASES.json'), 'summary': str(EVID/'VERIFICATION_SUMMARY.md'),
                  'phases_sha256': sha(EVID/'PHASES.json'),
                  'summary_sha256': sha(EVID/'VERIFICATION_SUMMARY.md'),
                  'canonical_cesaro_theorems': len(cesaro),
                  'command_records': len(records), 'retained_objects': len(objects['items'])}))
