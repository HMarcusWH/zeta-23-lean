# Round 8 reader corrections

Use these links when reading the frozen Round 8 specification and the 12 December
Step 4 notes. Line numbers refer to the Markdown source. The archived text and
proof status are unchanged.

## Links in the copied notes

The specification copied three notes verbatim into different directories. Open
the Step 4 originals to follow all their relative links, or use these direct links.

| Specification copy | Step 4 original | Destinations by source line |
| --- | --- | --- |
| [Theta bridge](../research/round8-native-20261214/specification/proofs/02-Theta-Bridge.md) | [Bridge](../research/step4-local-20261212/transfer/Bridge.md) | 6 [Comparison](../research/step4-local-20261212/local/proofs/Comparison.md) · 12 [Theta](../research/step4-local-20261212/local/proofs/Theta.md) · 97 [Shell](../research/step4-local-20261212/local/proofs/Shell.md) · 168 [Prediction](../research/step4-local-20261212/local/proofs/Prediction.md), [Leakage](../research/step4-local-20261212/transfer/Leakage.md), [LongField](../research/step4-local-20261212/local/proofs/LongField.md) · 172 [finite checks](../research/step4-local-20261212/transfer/verify_bridge.py) |
| [Shell](../research/round8-native-20261214/specification/sources/Shell.md) | [Shell](../research/step4-local-20261212/local/proofs/Shell.md) | 3 [Cayley](../research/step4-local-20261212/research/det2/Cayley.md) · 9 [Packet](../research/step4-local-20261212/research/det2/Packet.md) · 48 [Matrix](../research/step4-local-20261212/linkup/Matrix.md) |
| [Theta](../research/round8-native-20261214/specification/sources/Theta.md) | [Theta](../research/step4-local-20261212/local/proofs/Theta.md) | 3 [Sphere](../research/step4-local-20261212/local/proofs/Sphere.md) · 39 [Quarter](../research/step4-local-20261212/linkup/Quarter.md) · 115 [LongField](../research/step4-local-20261212/local/proofs/LongField.md) |

## Lean source ranges

Ten citations extend past the last line of the cited file. The links below open
the relevant definitions or proofs at the original commit `d50f2d2`.

| Step 4 note | Printed range | Corrected Lean source |
| --- | --- | --- |
| [Peak, line 60](../research/step4-local-20261212/advances/proofs/Peak.md) | L108-L162 | [AdmissibleData, L108-L159](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/AdmissibleData.lean#L108-L159) |
| [GWIN, line 156](../research/step4-local-20261212/advances/study/continuation/GWIN.md) | L47-L72 | [PrimeErrorDirichletSeries, L47-L64](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorDirichletSeries.lean#L47-L64) |
| [GWIN, line 204](../research/step4-local-20261212/advances/study/continuation/GWIN.md) | L8-L21 | [Targets, L8-L17](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S34Slack/Targets.lean#L8-L17) |
| [OnePrime, line 49](../research/step4-local-20261212/local/proofs/OnePrime.md) | L171-L185 | [TriangleLevelExponent, L171-L181](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Exchange/TriangleLevelExponent.lean#L171-L181) |
| [OnePrime, line 79](../research/step4-local-20261212/local/proofs/OnePrime.md) | L18-L68 | [ComparisonFormsOfRowPos, L18-L58](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean#L18-L58) |
| [Ribet, line 7](../research/step4-local-20261212/local/proofs/Ribet.md) | L130-L233 | [RibetElement, L130-L231](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/RibetElement.lean#L130-L231) |
| [Seesaw, line 27](../research/step4-local-20261212/research/m48/Seesaw.md) | L89-L119 | [EqualLinesOrbit, L89-L114](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/EqualLinesOrbit.lean#L89-L114) |
| [Seesaw, line 73](../research/step4-local-20261212/research/m48/Seesaw.md) | L201-L231 | [GradingsOfY, L201-L230](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/GradingsOfY.lean#L201-L230) |
| [Seesaw, line 99](../research/step4-local-20261212/research/m48/Seesaw.md) | L16-L43 | [MovedVacuumComb, L17-L30](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/MovedVacuumComb.lean#L17-L30) |
| [Seesaw, line 140](../research/step4-local-20261212/research/m48/Seesaw.md) | L168-L234 | [AdmissibleEvaluation, L170-L223](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/AdmissibleEvaluation.lean#L170-L223) |

## Brackets inside formulas

Nine expressions resemble Markdown links. Read the brackets as mathematical
notation in the following passages.

| Notation | Notes and source lines |
| --- | --- |
| Coefficients | [Prime 170](../research/step4-local-20261212/advances/proofs/Prime.md), [Local 192](../research/step4-local-20261212/advances/study/continuation/Local.md), [Native 98 and 117](../research/step4-local-20261212/advances/study/continuation/Native.md), [cutoff 181](../research/step4-local-20261212/blocks/cutoff.md), [replace 166](../research/step4-local-20261212/origin/replace.md), [TwistedLetters 210](../research/step4-local-20261212/research/m48/TwistedLetters.md) |
| Inverting a prime | [I19 122](../research/step4-local-20261212/advances/study/continuation/I19.md) |
| A commutator applied to an operator | [Source 46](../research/step4-local-20261212/dual/source/Source.md) |

Run `python3 -B -m research.RHRC.integration.documentation_combined.check_round8_publication --fetch-pins`
from the repository root to verify the publication and the corrected links.
