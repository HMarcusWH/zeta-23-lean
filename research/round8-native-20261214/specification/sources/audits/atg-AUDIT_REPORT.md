# Arithmetic tensor geometry — Round 8 critical audit

## Verdict

**I read the complete 104-page attachment and the complete proposed path. I did not identify a concrete fatal error in ATG's live interfaces. The audit supports a precisely conditional use of those interfaces; it does not independently verify the complete modular-flat construction or replace its external foundation.**

The most directly reusable result for ERH, Appendix A's Gaussian formula for abelian code tensors, has a comparatively short proof. I checked its main arguments in detail, including the positive-characteristic issue, and found no defect conditional on the ordinary spectral geometry imported from Geom. The modular plane needed by ACH has a much larger dependency: ATG's induction through compression, tagged routing and self-application, plus substantial imported geometric/combinatorial machinery. I read and traced this proof, but did not reconstruct every network or execute the entire construction.

The proposed path already distinguishes external-theorem-dependent closure from an independent native proof. That distinction should remain. This audit does not justify replacing it by “all external theorems independently verified” or “the new energy upper is kernel checked.”

## Scope and evidence

The source is *Arithmetic tensor geometry*, December 9, 2026, attached as `paper (6)(2).pdf`, SHA256 `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68`.

- All text on PDF pages 1–104 was read, including the two appendices and references.
- The entire 358-line proposed path was read.
- Pages 3, 27, 74, 77, 79, 83, 86, 88, 92, 93 and 96 were rendered and visually inspected.
- Exact local computations passed 320 finite-field flattening-rank checks, 84 code/digit-order checks, and four symbolic identities from the circuit construction.
- No theorem here was newly checked by a proof kernel. The local script is not an implementation of ATG's asymptotic construction and is not labeled an Encabulator result.

The per-page record is `READ_COVERAGE.csv`. The exact interfaces and dependency table are in `THEOREM_INTERFACE.md`. The machine-readable claim ledger is `CLAIMS.json`. Local check inputs and outputs are preserved in `local_checks.py` and `LOCAL_CHECK_RESULTS.json`.

## Findings that matter to the closure

### 1. The live chain is narrower than “all of ATG,” but still substantial

The ERH auditor identified Appendix A.1 and the copying inequality (A.3) as direct inputs for the code tensors underlying its geometric comparison. Those results use ordinary spectral flats and do not require the modular-flat induction.

The ACH auditor identified Theorem 5.8 in dimension two as an input to ACH A.1, and Appendix B as an input to its exterior-power estimates. The modular-flat induction therefore remains in the overall proposed chain through ACH. It cannot be removed merely because ERH's direct Gaussian-code formula has a shorter proof.

Theorems 16.4 and 16.7 are not blanket replacements for the companion paper's height estimates. They require detailed hypotheses. The ACH auditor reports that ACH supplies its own arithmetic selection machinery. I recorded ATG's transfer hypotheses to prevent an accidental unrestricted use, rather than assuming that a citation automatically verifies them.

### 2. The Gaussian formula survives the characteristic issue

For a subgroup code $C\le\prod_j A_j$, the flattening across $S\mid S^c$ has rank

$$
r_C(S)=\frac{|\pi_SC|\,|\pi_{S^c}C|}{|C|}.
$$

Rows have identical or disjoint supports. After reordering, the nonzero part consists of disjoint all-ones blocks. Each block has rank one in every field, including fields whose characteristic divides the code order. This rules out a tempting but incorrect objection based on averaging by the group order. No such division is used in this rank argument. [ATG p96, (A.7).]

The more delicate extrusion proof also handles this issue explicitly. Translation matrices commute and are invertible. Over an algebraic closure they can be simultaneously upper triangular even when they cannot be diagonalized. Conjugation by a diagonal monomial matrix degenerates them to their diagonal entries. The repeated diagonal characters are sufficient; they need not be distinct. Character factors are then extended to the ambient product group and canceled locally after a bounded-cost copying step. [ATG pp93–94, Lemma A.2.]

The proof's remaining step creates symbol-readable digits from cosets and localizes the copying cost to directional chambers using a zonotope. Its gather and distribute constructions yield opposite inequalities with the same limit. The limit is dominated by a fixed constant times the Gaussian norm, so its use of dominated convergence is justified at this fixed finite placement. [ATG pp94–96, Lemma A.4 and Proposition A.5.]

The conclusion is conditional on the supplied ordinary-flat, copying, scalar-extension and degeneration interfaces. Those interfaces are imported principally from Geom. It is not conditional on an extra characteristic-zero assumption.

### 3. No direct circularity was found in the modular-flat induction

The induction assumes a modular $k$-flat and excludes a modular $(k+1)$-flat. It derives the lower bound on opposite rails in the existing dimension $k$, then constructs a forbidden approximation to those same rails. The final contradiction does not require the missing $(k+1)$-flat. [ATG pp34–35 and74.]

The self-application in Section 15 is also expressly separated from recursively executing a controller to generate itself. The controller receives its own fixed program bits as read-only data and writes those bits into initialization checks for a guessed trace. The proof claims exact witness counts: one trace per accepted old selector/accelerator descriptor, and one encoding of each message assignment. The new selector need not equal the old selector guessed inside the trace. Those distinctions are essential and are present in the text. [ATG pp69–74.]

This establishes that two obvious forms of circularity are not present in the stated argument. It does **not** independently establish all of its resource bounds. The unresolved verification work is the complete construction and composition of the compression, sparse routing, task planning and unique-witness mechanisms, together with the external Geom results used to build them.

### 4. The error ordering and denominator budgets are substantive

The paper repeatedly permits a divisible error with arbitrarily large ordinary norm. It does not estimate that error as small. In the box argument it first expands the small error against $Y-L=Z+G$, bounds that sum, and only then separates the divisible terms. The analogous ordering is maintained in the wire-template substitution lemmas. This is the mechanism that prevents uncontrolled mixed-error products. [ATG pp29–31,37 and61–62.]

The denominator exponent cannot be dropped. A transparent stress test, also described by the paper, is the rank-one matrix

$$
A_{ij}=L^{i-j},\qquad L=2^{m^2},\quad 0\le i,j<2^m.
$$

Its diagonal is one. The entries below the diagonal can be canceled by integer multiples of $2^{m^2}$; the entries above the diagonal can be canceled by an exponentially small ordinary error. Thus it approximates the identity in precisely these two senses while having rank one. Its denominator exponent is $m^2(2^m-1)$, so the ratio of denominator bits to divisibility bits is large, and the denominator penalty in Theorem 6.1 is of order $m$. The printed theorems retain those losses and avoid this counterexample. A proposed adapter omitting them would be false. [ATG p18 and Theorem 6.1.]

At the final induction step, by contrast, the produced denominator is at most $E h^{O(1)}$, with $E=2^{h+o(h)}$. Corollary 8.5 then loses only $O(\log h)$, while the claimed compression gap is $\Omega(E)$. This last asymptotic comparison checks correctly. [ATG pp33,74.]

### 5. Transfer requires family-wide certificates and fixed quantifier order

Definition 16.1 bounds the tensor polynomial at **every complex assignment**. It is not enough that the chosen approximant happens to have low value. The proof changes the binary radix to a variable and later interpolates. A pointwise rank drop, such as a diagonal matrix with entries $1,z$ evaluated at $z=0$, does not persist at other evaluations and illustrates why the global certificate condition is necessary. [ATG pp76–78.]

Theorem 16.4 requires enough selected archimedean weight and accuracy to satisfy $\rho Q\ge H/g^4$, as well as controlled certificates at every conjugate and an exceptionally accurate distinguished embedding. The finite-place Theorem 16.7 requires a fixed algebraic chart and every-sheet complex approximations on at least half the base measure to $QJ^C$ bits for arbitrarily large fixed $C$, with the certificate bounds independent of $C$. Its scalar lifts and coefficient recovery were checked against this quantifier order. [ATG pp79–85.]

For Lemma 16.2, the power exponent $B$ is fixed before $J\to\infty$; the polynomial-degree bounds must be uniform in $B$. The enormous rounding precision is $s=\lceil2^{J^C}\rceil$, with $C$ chosen independently of $B$. Its logarithm remains a fixed polynomial cost, which is why the final gap $tg$ can dominate it for a sufficiently large fixed $B$. A text extraction can obscure these nested exponents; the page image confirms them. [ATG pp77–78.]

## Repair attempts and remaining limits

No repair to ATG was required by a definite counterexample found in this audit. I tested four potential failure points:

| Potential failure | Outcome |
|---|---|
| Characteristic divides code order | The proof uses triangularization and rank-one all-ones blocks, so this objection is resolved |
| Huge divisible errors contaminate the norm estimate | The printed ordering keeps $Z+G$ together until the small-error tail is removed |
| Induction assumes the next-dimensional lower bound | The final contradiction uses only the already existing dimension |
| Denominator growth invalidates the final rail contradiction | The produced growth gives only $O(\log h)$ loss, below the claimed linear gap |

The remaining limit is evidential rather than an identified falsity: the full modular-plane theorem rests on a large construction and external geometry that were not independently implemented or formalized in this pass. A complete independent verification would have to reconstruct that construction or admit it as an external mathematical theorem. It cannot be supplied by the finite local checks in this directory.

## Recommended claim language

An accurate final statement is:

> The source-specific analytic upper bound is established conditional on the explicitly stated ACH/ERH/Bridge tensor inputs. The attached ATG manuscript was read in full; its live interfaces and selected delicate steps were audited without finding a concrete contradiction. The modular-flat theorem and the external ordinary spectral geometry remain named mathematical dependencies, not newly kernel-verified results of this campaign.

Whether the **source-specific analytic upper bound** is in fact established depends on the separate root audit of Mellin/Perron, repairs, covariance coercivity and the bridge. This ATG report does not presuppose that result.
