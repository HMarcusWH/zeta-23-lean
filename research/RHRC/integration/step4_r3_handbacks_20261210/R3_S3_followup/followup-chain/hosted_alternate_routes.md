# Read-only hosted alternate-route inventory

## Authentication

`gh` is installed at `/usr/bin/gh`. The read-only command `gh auth status --hostname github.com` returned exit 1 and reported that it is not logged in. Neither `GH_TOKEN` nor `GITHUB_TOKEN` is present in the process environment. No token, credential file, or raw authentication output was printed or retained. The GitHub connector can read the repository's workflow metadata; that is separate from CLI authentication.

## Exact existing workflow choices

Source inventory: committed head `95ce9fd77b902fa0ad53393f87acb36ee4a7547c`. The remote workflow metadata below was fetched through GET requests only. No workflow was dispatched.

| Workflow | Remote ID / state | Dispatch inputs and actual scope |
|---|---|---|
| `step4-pr333-r2-composition.yml` | `447690551`, active | `workflow_dispatch` exists, with **no inputs**. Its fixed supplemental matrix is 15 scopes × two repeats; `s3-kernel-rank` is one of those 30 jobs. It also runs composition and 15 repeat-comparison jobs. There is no single-scope or alternate-only dispatch option. |
| `step4-pr333-s3-direct.yml` | `445858901`, active | `workflow_dispatch` exists, with **no inputs**. Its single job runs preparation, the original three-root stock check, alternate kernels, closure, and the relative-period follow-on. It does not invoke the new `direct4_qualify.py` driver and cannot select only M47 or only the alternate phase. |
| `step4-pr333-alternate.yml` | `440495687`, active | **No workflow_dispatch.** Its guarded PR/push route has only GWIN.02 and S34S.01 matrix entries. It is not the M47 or S3 direct route. |
| `step4-pr333-integrated-qualification.yml` | Inspected at the bound source head | `workflow_dispatch` exists, with **no inputs**. It runs broad compact/native matrices; it is not a narrow M47 alternative. |

Only `step4-pr333-r2-composition.yml` mentions `s3-kernel-rank` or M47 among the checked workflow sources. None invokes the new direct-four-root follow-up driver. A caller cannot select a matrix entry by supplying an undeclared `scope` input.

Consequently, no existing manual dispatch meets the requested **single M47 / unchanged current gate** scope. Dispatching R2 composition would launch the broad fixed matrix, and dispatching the direct workflow would launch its entire original chain. A new narrowly scoped hosted entry point, or an explicitly identified existing job rerun at the required source identity, would need separate preparation and authorization. This audit launched neither.

Exact source workflow hashes, event guards, matrices, and relevant commands are in `hosted_alternate_routes.json`. Current enabled-state responses are in `hosted_workflow_remote_status.json`; redacted CLI status is in `gh_cli_auth_status.json`.
