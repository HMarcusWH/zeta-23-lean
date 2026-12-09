# RHRC terminal-status runner

This directory contains the original one-command RHRC status runner.

It reports on the original R001 diagnostic and its registered inputs. For the
checked December endpoints, use the [verification index](../../../verification/README.md).

The runner can:

- run RHRC registry/regression checks;
- execute the retained R001 finite diagnostic;
- optionally build selected Lean targets;
- emit a fail-closed terminal status.

```bash
python research/RHRC/runner/run_all.py \
  --zeros 100 --grid 5400 --aperture-max 300 \
  --output-dir rhrc_final_output
```

Outputs include:

- `R001_RESULT.json`;
- `FORMAL_BUILD_STATUS.json`;
- `FINAL_ANSWER.json`;
- `FINAL_ANSWER.txt`.

## Claim firewall

A finite diagnostic PASS can never emit `RH_PROVED_TRUE`.

The terminal result may become proved only when `C_RH` and every theorem-relevant dependency are registered `PROVED_UNCONDITIONAL` through the formal promotion path.

The [R003 CCM/G1 record](../routes/R003_ccm_bridge/README.md), [claim registry](../CLAIM_REGISTRY.json) and [route registry](../routes/ROUTE_REGISTRY.json) describe the research programme to which this runner belonged. The [RHRC guide](../README.md) links those historical routes to later work.
