# Same-family completion from the original selected-index cap

Source inspected at PR #333 head `3dc7023b9ba36c191204914470ff7b6e2a8484ba`. This is a paper derivation and a Lean candidate pending compilation. The retained normalized period and reciprocal-height inputs keep their original arithmetic provenance.

## The same-family witness

Fix an admissible datum `D` with positive row dimension \(d\) and column dimension \(c\). Let `w : M48SelectedPrefix D` be the original selected prefix, with \(n\) rows \(y=w.y\), one rational scale and one translate set \(t\). Assume the actual certificate `D.IndexLe w.y δ` and its frozen cap

\[
\delta\le 5d\log(1+b^2)B,\qquad
n\ge (1-4/b^2)d.
\]

Here \(B=D.\mathrm{budget}\), \(\ell=D.\mathrm{logB}\), \(L=\ell B\), \(b=e^\ell\), \(H=D.\mathrm{mainHeight}\), \(m=D.m\), and \(r=D.\mathrm{remainder}\). Give `fixedCompletion_of_relative_span` the physical covolume exponent \(V=n(H-mr+L)\) and the literal `IndexLe` proof on \(y\). Supply the common period from `trace_common_period` before choosing the complement. This extends \(y\) by actual generators \(z\) of size \(k\) with \(n+k=d\). It preserves the period, fitting twists, each generator's integrality and ordinary norm, and both local block recombinations. The new loss sequence and prefix matrices are obtained by eliminating the supplied `IndexLe` certificate. Each block recombination acts on the same row family. The local matrices may differ between the two embeddings. The determinant charge is \(2\delta\) plus the complement price.

Use the direct Fischer covolume and the actual Schur bound on this same completion. In both witnesses use `Data.s3_heightLe_volume_ratio_sq_of_row_pos` on the same fit family, with the supplied positive row dimension. `m49_price_eighth` gives the actual complement price \(Q+kg\le k b^3/8\). The paired-height receiver then gives

\[
d(H-2L)\le V+2\delta+Q+kg.
\]

This constructs the full witness at \(K=b^3/8\) and \(J=0\) for S4. The selected aggregate receiver uses \(J_{\rm short}=2\delta\) and the actual \(Q,g\).

## The original cap pays the completion

Admissible-data estimates give \(\ell\ge64\), \(b\ge1000\), \(b\le L\), and \(|H|\le b^3\). The logarithmic estimate follows from \(1+b^2\le2b^2\) and \(\log 2\le 1\le\ell\), so \(\delta\le15dL\). The original near-spanning condition gives

\[
kb^2\le4d,\qquad 0<(63/64)d\le n\le d.
\]

Therefore

\[
k(b^3/8-H)\le (9/8)kb^3\le (9/2)db\le (9/2)dL.
\]

Combining the base, index and defect terms gives

\[
(2d+n)L+2\delta+k(b^3/8-H)
\le (3+30+9/2)dL
= (75/2)dL
\le 63dL
\le n\ell L.
\]

This is the original S4.06 numerical inequality. The same calculation with \(Q+kg\le k b^3/8\) pays the original selected aggregate budget. No estimate of the index optimum is used. It is enough to instantiate the original cap using R3-03's raw cost bound on R3-02's actual intermediate matrix at the complete marked cutoff. This receiver uses only the supplied index on \(y\), including its original all-place quantifiers. It does not construct an index for an arbitrary caller family.

## Optional sharper consequence for rebased value bounds

R3-03's endpoint comparison gives a hard-nonsplit multiplier \(129/(3\ell)=43/\ell\) against `allowedLoss`. R3-04 gives a separate Fourier level price of at most \(480B/\ell^2\) per translate-column factor. At the original unmarked and ordinary unit-scale primes the identity matrices contribute zero. For \(\ell\ge1000\), summing the hard marked prices and adding the level once therefore gives

\[
\delta\le(43/\ell+480/\ell^2)|t|cB\le |t|cB/20.
\]

Because \(|t|c\le 5d\log(1+b^2)\le15d\ell\), the same original weak near-spanning prefix now gives total budget at most \(9dL\le(64/7)nL<(23/2)nL\). Substituting \(V=n(H-mr+L)\) into the paired height and using the eighth complement price yields \(mr\le(23/2)L\). This gives a value-level premise for a receiver that accepts the corresponding remainder bound. The existing `M50TaggedSupply` type still requires its different strong prefix receipt.

## Qualification boundary

The scratch Lean candidate contains the scalar budget, the same-family height and quotient construction, and the two frozen supplier projections conditional on `M48SelectedIndexSupply` and positive actual row dimension. Exact rational controls covered 2,187 scalar cases. Lean 4.35.0 and the compact source object chain were unavailable locally. No proof-body, kernel, or dependency qualification was performed. The R3-03 input still needs actual single-mark B051/B052, physical-transfer, level and all-place certification under the permitted provenance cut. The period trace retains credited grid and dual-pairing results. The fixed-prefix receiver does not establish an independent reconstruction of any of these inputs.

[R3-03 raw marked-endpoint handback](https://docs.google.com/document/d/1G2qc7gpEDo1BO_L7v_ghOfKD9sWUeEVS/edit) · [R3-04 whole-source handback](https://docs.google.com/document/d/1lB_wKsq4EBZLsSopdYArMm28yKsWmDb_/edit) · [Common period and fixed completion](https://github.com/HMarcusWH/zeta-23-lean/blob/3dc7023b9ba36c191204914470ff7b6e2a8484ba/Zeta23Arithmetic/Research/Step4Compression/Continuation/RelativePeriodCompletion.lean#L32)

## Parallel S4 route from the whole-source index

The R3-04 donor at `70a63db2bea1bb78beca90c583d517d66ee98f42` supplies a direct universal `IndexLe` on the entire admissible input family. `exists_hybrid_rational_scale` chooses one positive rational \(q\), its ordinary log bound and its exact valuations. Applying `hybrid_short_norm` to the same \(q\) supplies one spanning set \(S\subseteq D.\mathrm{integralRamified}\) with the original ordinary bound, in fact with the sharper \(2\log P.d\) saving. For every \(t,n,y\) satisfying the original image predicate, `m48_whole_source_family_index` takes those valuations and proves the literal `D.IndexLe` at price \(\rho_\ell |t|cB\), where

\[
\rho_\ell=128/(3\ell)+1441/(3\ell^2)\le1.
\]

This covers dependent and empty families and requires no selected-prefix hypothesis. Retain the very same loss function and local matrices. Widen only the bound on finite sums from \(\rho_\ell |t|cB\) to \(|t|cB\). This fills the original `M48Normalization.index_bound` field, with \(q\) and \(S\) chosen before the family. `WholeSourceNormalization.lean` exposes both the original normalization and the sharper universal price on that same rational. Its assembly calls neither the old marked-product cap nor the old hybrid index and normalization endpoints.

The original S4.05 and S4.06 witness at \(\delta_0=|t_{\rm used}|cB\) can use `taggedSupply_iff_normalization_via_trace` and then `S4.height_completion_receipt`. This chooses the strong row family once, constructs the completion with its actual local index, and uses that same family at \(K=b^3/4\), \(J=0\). If the discounted \(\delta_\rho\) is needed in the actual witness, construct the new `IndexLe y δρ` before calling `fixedCompletion_of_relative_span`, on the same \(y,V\) and common period. The current strong-prefix getter returns an existential without an equality connecting its normalization to the caller's \(q,S\). To use the discounted bound through that route, expose that equality when selecting the basis or build the tagged basis directly from the original \(q,S\). The old tag's fixed price cannot be changed by relabeling it.

The three R3-04 source files, including its earlier `UniversalSourceDepth` predecessor, need qualification against the exact compact stage. The first marked type, source covariance, physical transfer, level Fourier index, ordinary seesaw, grid period, and reciprocal comparison remain retained inputs. The wrapper does not replace them or give an independent reconstruction. [R3-04 whole-source index at published head](https://github.com/HMarcusWH/zeta-23-lean/blob/70a63db2bea1bb78beca90c583d517d66ee98f42/Zeta23Arithmetic/Research/Step4Compression/S4/WholeSourceIndex.lean#L147) · [Literal normalization type](https://github.com/HMarcusWH/zeta-23-lean/blob/3dc7023b9ba36c191204914470ff7b6e2a8484ba/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean#L22)
