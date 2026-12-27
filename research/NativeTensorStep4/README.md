# Native tensor Step 4

This package connects the [order-one targets](../../Zeta23/Step4Compression/Native/S5/Targets.lean)
and the [original C1 contract](../../Zeta23/OPICARound4/ArithmeticFrontier/MomentSlices.lean)
to the locally included OpenAI arithmetic. It uses the [S5 compilation environment](../S5Transfer/README.md)
at Lean 4.34.1. The source baseline is [c60de92](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad).

## Implementation and verification order

1. [Witness](NativeTensor/Witness.lean) fixes the normal closure over the rational field and a digit prime with $q \ge 10^6$. A supplied zero with $1/2+t < \Re \rho < 1$ gives a Frobenius pole, a selected weight and frequent excess at a single automorphism and set of scale parameters. The scale index may depend on the witness. The proof uses the rational continuation identity inside [Rational](../S5Transfer/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean). That file also defines a conditional RH theorem. The supplier audit checks actual proof dependencies.
2. [Compare](NativeTensor/Compare.lean) uses `arithmeticBound` to obtain both prices. At those same prices `gainLowerBound` fixes the admissibility budget. The upper theorem then supplies a cap $B$. Intersecting its eventual bound with the eventual construction for $B+1$ contradicts frequent excess.
3. [S5](NativeTensor/S5.lean) uses the [native exact rate](../../Zeta23/Step4Compression/Native/S5/LongRateComplete.lean). If a joint horizon failed at $\varepsilon>0$, then $D>\varepsilon/2$, where $D$ is the [actual displacement supremum](../../Zeta23/OPICATerminal/DisplacementCore.lean). Otherwise the rate limit gives a sufficiently late admissible horizon, and exponentiating gives the absolute bound there. Strict selection produces the zero needed in step 1. Check the S5 proof before building C1.
4. [C1](NativeTensor/C1.lean) uses the [both-parity comparison](../../Zeta23/OPICATerminal/PowerDetectorSupply.lean) with its own $\delta>0$. Set $t=\min(\delta/12,1/8)$. If $G(x)>A x^{1/2+t}$ for $x\ge 2$, the [literal ramp envelope](../../Zeta23/OPICATerminal/Analytic/LiteralRampBound/DisplacementBound.lean) implies $D>t$. The same witness argument rules this out. The [energy receiver](../../Zeta23/RHReference/CompactEnergyClosure.lean) gives $E(Y)\le A^2Y^{3t}/(2t)$ eventually. Since $3t<\delta$, the error is at most $1/n$ at a common late aperture. `cofinalBoth` keeps both full slices there. `nativeC1` supplies the exact disjunctive contract.
5. [Finish](NativeTensor/Finish.lean) applies the [generated even and odd trial-pair consumer](../../Zeta23/RHReference/Step123MomentHandoff.lean) to C1. It is the only new declaration returning stock RH.

S5 and C1 share the tensor comparison. Neither imports the other. The native parity theorem splits on $D=0$ and proves both cases. In its positive case it uses $\delta=D/2$. No unconditional zero-displacement result is supplied. The argument still uses the analytic detection of a zero and the full strength of the OpenAI input. It establishes no independence from that arithmetic and gives no direct tensor estimate of the native weights without zero detection.

## Source and proof boundaries

| Root in `Zeta23.NativeTensor` | Expected result | Project modules in the import closure |
| --- | --- | ---: |
| `orderOne` | `S5Abs 1 ∧ S5Contract 1 0` | 1,391 |
| `nativeC1` | `CofinalMomentSliceVanishingErrorBounds` | 1,648 |
| `throughGeneratedPair` | `_root_.RiemannHypothesis` | 1,649 |

The three stages together use 1,705 project modules. Both suppliers import 1,013 OAI modules, 320 shared native modules and two common bridge modules. The original source validator checks all 1,397 historical inputs under its unchanged rules. Its old transfer roots are excluded from compilation here. [The C1 extension](c1-sources.json) adds 312 SHA-256-bound native inputs. Only the conditional `CompactEnergyRate`, `CompactEnergyClosure` and `Step123MomentHandoff` modules from `Zeta23.RHReference` are admitted. Compatibility edits apply only to staged copies. See [the inherited edits](../S5Transfer/port.json), [the additional edits](c1-port.json) and [attribution](NOTICE).

The [audit](audit/Audit.lean) traverses theorem bodies, types and structural rules with [AuditCore](../../Zeta23/OPICANativeTerminal/AuditCore.lean). It checks the origin of each project declaration and requires the actual selector, prime selection, Chebotarev, digit prime and two tensor bounds. It rejects the old endpoints, the displacement equivalence and unconditional intermediate results of the forbidden types. It separately checks the generated pair at the final root. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`.

This is a dedicated source-port profile under [Round 8 §8](../round8-native-20261214/specification/BUILD.md). The printed theta-band reconstruction, `Expansion → Equation10`, other independent suppliers and the repository's manual admission decisions retain their own scopes.

## Reproduction

From the repository root with Python 3.11 or later, run the source and regression checks.

```sh
python3 -I -B research/NativeTensorStep4/build.py sources
python3 -I -B research/NativeTensorStep4/test_build.py
python3 -I -B -O research/NativeTensorStep4/test_build.py
```

Use an installed Linux Lean 4.34.1 and the prebuilt Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Supply a fresh path outside the checkout. The following command runs all stages. Select `s5` or `c1` in place of `finish` to stop after that stage.

```sh
python3 -I -B research/NativeTensorStep4/build.py finish \
  --lean-home "$LEAN_HOME" --mathlib "$MATHLIB" --out "$OUT" --jobs 3
```

[The workflow](../../.github/workflows/native-tensor-step4.yml) binds the checkout and runs these checks. Development pushes may reuse hashed inherited objects and always recompile the new modules. The receipt identifies any reuse. A manual run starts clean. No proof object is read from the root Lake project.

[The kernel check](verify.py) uses a separate challenge importing the original target definitions, and an import-only solution combining the completed stages. The comparator fixtures include challenge stubs and deliberately invalid controls in separate temporary directories. No proof source imports them. The check requires a valid probe to pass, a mismatched statement, extra axiom and corrupted proof to fail for their intended reasons, and the real export to pass Lean default, Lean paranoid and Nanoda. The source compiler, exporter and judge are pinned separately. See [the runner](check.sh).

Inspect `modules.jsonl`, the three stage reports, their audit inventories and `checks/receipt.json` in the artifact for the exact run. A source scan, a partially compiled stage or an older tensor receipt cannot certify these roots.
