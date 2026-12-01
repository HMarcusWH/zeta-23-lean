# Owner-approved sharded historical corpus

The existing single-artifact mode is preserved. For a packet too large for one
2 GiB archive, the operator may supply an approved index artifact containing
only `SHARDS.json`. Its schema is `OPICA_MSM_CORPUS_SHARD_INDEX_V1`, with
`approval: OWNER_APPROVED_PUBLIC_ACTIONS_INPUT`, the SHA-256 of the complete
packet's `manifest.json` in `packet_manifest_sha256`, and `shards`: a list
of distinct numeric `artifact_id` and `archive_sha256` pairs. Point the
existing MSM_CORPUS_ARTIFACT_ID and MSM_CORPUS_ARTIFACT_SHA256 variables at the
index artifact, with the existing explicit approval variable.

Every shard is independently downloaded and checked against both its GitHub
artifact metadata and its archive bytes. Extracted member paths must be
disjoint. The merged packet is passed to the unchanged complete V2 source
manifest and source-span verification. Missing required members, a wrong
manifest, nested shard indexes, path escapes, and over-budget packets fail
closed. Up to 64 shards and 12 GiB aggregate extracted bytes are supported,
subject to hosted runner disk availability. An operator must use an adequately
provisioned runner for larger packets; a partial corpus is not accepted.

Do not upload private source documents to public GitHub Actions without explicit
owner approval. Neither a folder listing nor local hash inventory grants
publication permission or proves complete source acquisition.

V5 adds a finite falsification preflight and per-trial Linux individual-process
RSS measurement. These are separate from source-matched historical falsification
and historical end-to-end compiler benchmarks. The prior launch blockers remain
until the corresponding evidence exists. No research or terminal claim is
promoted.
