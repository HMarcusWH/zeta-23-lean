# Step 4 · From a fixed cutoff to a whole window

**Research continuation · 12 December 2026 · [PR #333](https://github.com/HMarcusWH/zeta-23-lean/pull/333) · [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101)**

**The bounded-aperture result now covers every cutoff.** The [new proof](Window.md) gives
$$
 M_{\mathrm{canonical}}(L,K)\succeq e^{-1\,200\,001}I
 \qquad(0<L\le4,\ K\ge0).
$$
It applies even before imposing endpoint, parity or pole constraints. Its ingredients are the zeta explicit formula, a published finite-height theorem, a reproducible integer computation and a frequency average that pays for all remaining zeros. The constant is small and independent of $K$. The previous [cutoff-three result](D2.md) has the better constant in its narrower range.

**RH, unbounded-aperture C1 and the independent Step 4 supplier remain open.** The new geometric estimate has substantial retained arithmetic hypotheses. The parity theorems describe consequences of hypothetical zeros. The Möbius estimate is a relative saving. These logical distinctions matter to the research claims.

## Reading order

* [The length-four theorem](Window.md) stands alone. The integer program proves 74,350 disjoint, separated brackets and a Jensen sum above 192,634. No spacing statistic from an external zero table enters the proof.
* [The joint arithmetic calculation](Synthesis.md) combines the new proofs at one datum. On the stated lower inputs the cost falls from $2.00012\ell B$ to $101B/\ell^{2/3}$ on the original normalization. A different permitted family gives $5\cdot10^9 B/\ell^2$. The [rebase construction](Rebase.md) independently determines how to choose the scale and what prevents the thick set from having polylogarithmic reciprocal density.
* [The signed Möbius tree](Native.md) proves a power saving at positive depth, with the exact comparison still needed in equation (12).
* [The same-cutoff parity argument](Ties.md) treats the low modes. [Quartic](Quartic.md), [the second correction](Correction.md), [integer transitions](Skips.md) and [the final count of missed crossings](Interpolation.md) address the actual changing cutoff under a stronger spectral hypothesis. These chapters concern pole-neutral ground energies. The historical numerical D2 panels are a separate issue.
* The chapters after the new work reproduce the first volume for its definitions, proofs and inputs. When estimates have improved, the new chapters specify the changes. Symbols are local to each chapter.

## The eleven paths

| Path | Present paper result | Independent work still required |
|---|---|---|
| S1-N2 | [Positive-window energy](S12.md) and the [quantitative conditional energy](Synthesis.md) on the same allowed prime | Supply the small-exponent bound on the rich population or on the required avoiding primes. |
| S2 | [Finite prime criterion](Grid.md) and the conditional estimate $R_d(x)\le x^{-1/2}\exp((2\sqrt{22}+o(1))\sqrt{\log x\log\log x})$ | Verify the lower arithmetic inputs or prove signed cancellation directly. |
| S3 | [Orbital](Orbital.md) derives the actual clipped covariance and transfer. The missed dimension below $.99C/D$ is at most $20001D/b^6$ in the Petersson metric. | Establish or independently qualify the mass, unfolding, local-level and global sieve inputs, plus the physical comparison where needed. |
| S4 | [Local](Local.md) and [Gauge](Gauge.md) give the marked tests, the improved nonlevel coefficient 1.39, two ordinary prices and the common local inclusions. | Validate the remaining geometric tests, null-cone reduction, good data and seesaw. |
| S4.Q | [Heights](Heights.md) derives period selection, simultaneous twists and forward and reciprocal heights. | Verify the lower arithmetic inputs in Heights §8. |
| S34 | [Attachment](Attachment.md) derives three local period extensions from the constituents and gives an exact simultaneous loss formula. | Uniform integral defect control and the global attachment, balanced rows and patching inputs. |
| S34+ | [TableCost](TableCost.md) and [Synthesis](Synthesis.md) give the sharper joint price and preserve the original aggregate separately. | Independent validation of all inputs on the same family. |
| S34+.S | [Rebase](Rebase.md) supplies the datum down to $\ell=(10^6\log x)^{12}$ and proves a density obstruction. | The uniform or restricted actual price used by the signed residual. |
| GWIN | [The fixed-modulus selector](GWIN.md) controls the late time. [Rebase](Rebase.md) treats growing prime-window moduli separately. | Lean transfer and the independent first-scale estimate. |
| S5 | [The retained field](S5.md) and [discarded terms](S5_field.md) identify where a strict saving must occur. | Prove contraction of the retained signed quotient. |
| S5.P | The fixed quadratic goal fails. [Native](Native.md) gives savings on signed squares, paths and graphs at positive depth. | A lower comparison with total energy at one such depth or an independent absolute estimate. |

## Other routes and open claims

Under a unique attained positive maximum displacement, [Ties](Ties.md) proves exact ties and both strict branches at the same cutoff, including $K=3$, without requiring a spectral gap. With a single dominant quadruple and a gap, [the interpolation proof](Interpolation.md) shows that at most $O(X^{4/5})$ of the half-periods indexed by $[X,2X]$ can miss an exact negative tie at the literal moving degree. The assertions concern **real** apertures. The proofs are conditional on those zero configurations. Neither result exhibits an off-line zero.

The [original signed Schur test](Schur.md), [damped range](AB.md), [smooth visibility taper](Taper.md) and [prolate comparison](Prolate.md) retain their previous limitations. The independent all-height estimates, continuous contact with its complement, general parity exclusions, native undamped contraction, and the full R001, R002 and R003 statements remain outstanding. Neither a bounded support nor a finite certificate gives the cofinal aperture statement. The [claim registry](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/CLAIM_REGISTRY.json) remains at 339 proved unconditional claims and four open claims on the pinned commit.
