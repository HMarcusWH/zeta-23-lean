# Two ways to shorten Step 4

**Research record · 12 December 2026 · [Draft PR 333](https://github.com/HMarcusWH/zeta-23-lean/pull/333) at [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101).** The two goals are to shorten the existing arithmetic proof and to remove its use entirely. The full mathematical task remains open. These are paper proofs, conditional compositions and finite controls. No Lean compilation, dependency qualification or repository change is represented here.

## The shortest statement to attack

Start with [the Cayley calculation](det2/Cayley.md). A fixed smooth vector $g$ and an explicit translated average $v_n$ give one sequence $Z_n=W(v_n,g)$ on the canonical Weil form. The diagonal values are exponentially close, and both vectors have bounded physical norms. The remaining estimate is

$$
 \forall N\ \exists n\ge N\quad |Z_n|\le1.
$$

If any off-line quartet exists, the calculation gives exponential growth along **all** sufficiently late indices. The supremum of the transformed growth rates is then attained even when the real-part supremum is not. The modulation resolves all ties. The criterion requires no geometric arithmetic upper. The finite estimate through $10^{27}$ uses published low-zero verification and does not address arbitrarily late indices.

[The fixed-aperture comparison](det2/Aperture.md) explains why even complete data on one interval are insufficient within the class of symmetric spectra considered here. The comparison shares the exact finite-height zeros, any chosen finite order of pole normalization and every smooth Weil pairing on that interval. A distinct comparison loses the global Dirichlet series. It cannot establish or refute the claim for zeta.

## Arithmetic and spectral results

| Route | Result in this collection | Boundary |
|---|---|---|
| S1-N2 and S2 | [A filtered comparison](s12/FilteredJet.md) removes the supplementary all-height twist constraint from an alternative selected criterion. [Moving primes](s12/DoubleRange.md) extend the comparison to $D^2$. | The full signed upper with one fixed prime and the positive energy bound remain open. |
| S3 | [Positive rows](rows/Rows.md), [actual projected ranges](s34/Coverage.md), physical multiplicities, and an affordable family on the stated lower inputs. | The restricted orbital second moment and complementary estimate still carry source dependencies. |
| S4, S4.Q, S34 and S34+ | [Uniform physical clearing](m48/Transfer.md) and [one common basis](rows/OneDegree.md) give the short and two-sided height comparison on retained geometry. | Fit, period, attachment, local and integral comparison inputs require independent validation. No net code reduction is certified. |
| S34+.S and GWIN | [A bounded search interval](rows/FixedWindow.md) and one exact degree with $\log b\sim(10^6\log z)^6$. | It is the second-scale residual that becomes small. The selected first-scale price is the essential estimate. |
| S5 and S5.P | [Divisibility layers](s5/Divisibility.md) save powers for large marks. The [real saddle](s5/Saddle.md) excludes a polylogarithmic bound for the raw negative energy. | Small marks and the unmarked signed sum remain. The lower bound is compatible with every positive power. |
| C-Schur | [A shrinking interval](schur/SchurShrinking.md) with deletions and [the degree-three obstruction](schur/SchurThree.md) at an attained edge. | The independent bound on the actual signed loss is missing. |
| Canonical Weil | One mixed pairing, [a compact gamma average](det2/Packet.md), [a degree-three determinant](det2/DegreeThree.md), and a [bounded extension of the earlier sine test](det2/Edge272.md). | The parameters in these tests have different meanings. Their finite ranges cannot be combined into an unbounded one. |

## How to read the dependencies

For the arithmetic comparison use OneDegree §§1–2 for the scale and §§3–4 for the retained height argument. Rows supplies the dimension and bad shares. Coverage §§1–7 supplies the choice of tags. Skip Coverage §8 on the branch that uses Transfer. The latter uses the definite class, finite seesaw and twisted-letter calculations.

Sources include the [earlier continuation](../advances/study/continuation/README.md), [Step 4 advances](../advances/proofs/README.md) and [two-vector paper](../sources/spectral/Determinant.tex). Each chapter specifies its retained inputs. The arithmetic construction is attributed to Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`, as identified by the pinned repository.
