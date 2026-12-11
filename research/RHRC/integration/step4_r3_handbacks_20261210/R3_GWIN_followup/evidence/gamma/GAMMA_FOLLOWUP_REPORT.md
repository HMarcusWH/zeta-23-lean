# Gamma fixture successor-provenance implementation

Implemented the isolated, source-only proposal under `verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/`.

Final executions bind source `880e0f7027a5b9404e715c8a3359d185e610c841`, tree `98498fc49b46e263c49f0b0ad2929e8f818ea38b`. Both normal and optimized runs validated the exact five-fixture / four-repaired-file / five-transition proposal, and their JSON records are identical. Each mode passed 33 controls.

The original seven-route scope and all original freeze fields remain intact. Weighted retains both 6b2e219 and 46e3063 transitions; GammaSuccessor and GammaOriginal each retain 6b2e219; Rebase retains ad5f590. AdditionalWeighted remains the unchanged control. All original and published byte snapshots, commit/tree metadata, blob identities, SHA-256 digests, exact ordered operations, nine central policy input pairs, and four candidate source pairs are authenticated.

The actual unchanged central original driver was executed separately and still failed at its original guard with exit 1 and `ValueError: fixture freeze differs`. No guard is changed or bypassed. Central adoption is required before any canonical qualification can consume the proposal; no Lean, closure, alternate-kernel or proof acceptance is claimed.

The current source checkout is sparse; the validator authenticates source Git objects and compares an explicit read-only full fixture/policy tree. The optional history repository only supplies already present authenticated historical objects; no fetching or ref mutation occurs.

## Deliverables

- `/workspace/scratch/db99f545cc66/source/verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/validate.py` — SHA-256 `4ac67a9852cdd18407a4bc1c04e45bd6466884b882c91e27706396009c2dedb9`.
- `/workspace/scratch/db99f545cc66/source/verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/manifest.json` — SHA-256 `f0518f32def98969d54bee59ecf664512f06164165e82fc6ff119bb216743424`.
- `/workspace/scratch/db99f545cc66/source/verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/test_validate.py` — SHA-256 `22fc1ec4e1e9326e0ac5c82fc848b69996ae4926ecef5ff100cc9169448fe068`.
- `/workspace/scratch/db99f545cc66/source/verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/README.md` — SHA-256 `3009ad3675a086767fd9c94d59aed9fad77945d73d79bf826972826a75fd9762`.
- `/workspace/scratch/db99f545cc66/followup/gamma/proposal-final-normal.json` — SHA-256 `34237f18de1753a3bbaf11f924e6babe398f540422d916c83f2a70f75ca4bfa1`.
- `/workspace/scratch/db99f545cc66/followup/gamma/proposal-final-optimized.json` — SHA-256 `34237f18de1753a3bbaf11f924e6babe398f540422d916c83f2a70f75ca4bfa1`.
- `/workspace/scratch/db99f545cc66/followup/gamma/controls-final-normal.log` — SHA-256 `0a18381b581f63cdd34999adb6b5d36ac779f3b2c9e90cd4d6d91b895e03a8fd`.
- `/workspace/scratch/db99f545cc66/followup/gamma/controls-final-optimized.log` — SHA-256 `79ce6724ad3379a72d5f11e90b93cd81aa61e828fc97a679ac7faa27d093f858`.
- `/workspace/scratch/db99f545cc66/followup/gamma/central-original-guard.log` — SHA-256 `31e65220689ca0d71181a66bd8f27c1bb456107dbb969a705c0ddb27ecb09804`.

## Sealed-head revalidation

The same unchanged validator subsequently passed at sealed head `26ff6788d9bb4633273d751108b99ea205c688b9`, tree `ae7e7ae85bfa407baf08ef6cd75de6d106665d9c`. The fresh source-only output is `proposal-sealed-head.json`, SHA-256 `be4b02faf9a2dd22d7fc770f1aed502ab5c02f74932e1a9c6b549063bfc3c549`. The earlier 33 normal and 33 optimized controls remain separately recorded; no new compiler or proof qualification is claimed.
