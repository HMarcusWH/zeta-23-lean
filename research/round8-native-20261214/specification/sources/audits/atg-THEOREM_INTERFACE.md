# Arithmetic tensor geometry: theorem interfaces and dependencies

## Source and audit convention

Source: the attached **Arithmetic tensor geometry**, dated December 9, 2026, 104 PDF pages, SHA256 `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68`. Page numbers below are PDF page numbers, which agree with the printed numbering. All 104 extracted pages were read. Eleven decisive pages were also rendered and inspected. Reading a proof and checking selected steps are different from independently reconstructing or formally checking the whole proof.

The companion name **Geom** means reference [32], *Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026. Its complete proof is not contained in this attachment and was not independently audited here. References to its conclusions below describe the declared imports of ATG, not a new verification of Geom.

## 1. Which ATG inputs actually enter the proposed closure?

Coordination with the ERH and ACH auditors identifies three live interfaces:

| Interface | Where ATG establishes it | Role in the companion papers | Audit status |
|---|---|---|---|
| Modular rational Euclidean plane | Theorem 5.8, p16; proof §§6–15, ending p74 | ACH A.1 imports the dimension-two case to construct arithmetic-compatible functionals | Complete text read, dependency/precision/limit order traced; extensive compression construction not independently implemented or formalized |
| Gaussian cut formula for abelian subgroup-code tensors | Theorem A.1, pp92–96 | ERH uses it to identify baseline share-tensor values across its functionals; ACH also cites it | Local proof checked in detail conditional on ordinary Geom spectral geometry; 320 exact finite-field rank checks and 84 digit-order checks passed |
| Scored exterior-power formula | Theorem B.1, pp97–103 | ACH Appendix B uses it in its exterior-power estimates | Complete proof read and proof structure checked; no independent implementation of its spectral/Hahn–Banach argument |

ATG Theorems 16.4 and 16.7 are strong arithmetic transfer statements, but the ACH auditor reports that ACH supplies its own detailed height/selection machinery rather than simply applying these statements. Their exact assumptions are recorded below to prevent a broader-than-stated use. ERH's direct Gaussian-code import does **not** by itself depend on the modular-flat induction; the latter remains in the overall chain through ACH A.1.

## 2. Ordinary spectral geometry and normalization

For a finite set of points (S), write 

$$
\Delta(S)=\tfrac12\operatorname{perimeter}(\operatorname{conv}S)
$$

in the plane, with a segment having width equal to its length and a singleton width zero. In higher dimension the paper uses its normalized Gaussian mean width.

The ordinary value is $H=a\log_2\phi$, with $\phi$ a restriction-monotone, multiplicative and direct-sum-additive tensor spectral point. Compatibility under adjoining trivial factors is essential: it is not an unrelated spectral point chosen separately for each support. The whole-flat quantity $P_k$ is the pointwise supremum over compatible ordinary systems on the entire $k$-flat, over the specified scalar field.

For products of shared indices

$$
Y=\bigotimes_\nu D_{I_\nu}(d_\nu),\qquad
w(Y)=\sum_\nu\Delta(I_\nu)\log_2d_\nu,
$$

every ordinary flat functional has value $w(Y)$. For a tensor sum on fixed support $S$,

$$
H(\sum_{j=1}^mT_j)\le\max_jH(T_j)+\Delta(S)\log_2m.
$$

The auxiliary support must be removed before this sum rule is applied on the desired output support. The supremum itself is not a single semiring homomorphism, so multiplicativity/additivity must be applied to each constituent before taking the supremum.

| Imported interface | ATG location | Declared external source |
|---|---|---|
| Compact spectrum; strict spectral comparison; scalar extension preserving all ground-field values | Proposition 3.1, p8 | Geom Lemmas 2.2–2.3; Strassen comparison machinery |
| Joint convexity of placements; complete geodesic extensions; completion, scaling and pointed ultralimits | Lemma 3.2 and Proposition 3.3, p9 | Geom §§2–4 |
| CAT(0) squared midpoint inequality | Theorem 3.4, p9 | Geom |
| Copying a readable label at cost equal to the increase of width times its bits | Corollary 4.1, p9; (A.3), p93 | Geom Proposition 5.2 |
| Flat diagonal law and first variation | Theorem 4.2, pp10–11 | In-paper argument using Geom Theorem 5.3 |
| Exact cube corners fill a Euclidean cube | Lemma 5.6, p15 | Geom §4.4 |
| Invariant functionals on Hilbert space | Corollary 5.9, p16 | Modular flats plus Geom Theorem 6.1 frame construction |

## 3. Modular comparison: exact quantifiers

Definition 5.1, p12, for dyadic tensors in specified bases on the same set of at least two points:

$X\preceq_M Y$ means that **for every** $\varepsilon>0$ and positive integer $c$, **all sufficiently large** $n$ admit

$$
X^{\otimes n}=P_n+G_n+L_n,
$$

where $P_n$ is a restriction of at most $2^{\varepsilon n}$ direct copies of $Y^{\otimes n}$, the local maps are dyadic of height $O_{X,Y,c,\varepsilon}(n)$, $G_n$ is entrywise in $2^{cn}\mathbb Z$, and each entry of $L_n$ has magnitude at most $2^{-cn}$. The hidden constant is allowed to depend on the requested precision and selector rate. The large divisible error has **no archimedean norm bound**.

Lemmas 5.2–5.4, pp12–14, establish the preorder, its spectral comparison and even-radix compatibility. Lemma 5.3 uses the abstract preordered-semiring spectral theorem, cited as [44, Theorem 3.22]. The paper's block argument upgrades that theorem's asymptotic comparison to Definition 5.1's all-large-powers version.

Theorem 5.8, p16: for **each positive integer dimension** there is a modular spectral flat. Its proof is not available at p16: it is the induction completed on p74.

### Induction dependency and noncircularity check

1. Proposition 5.7 gives a modular line and says that absence of a $(k+1)$-flat gives a uniform forbidden-cube gap.
2. Assuming only the existing $k$-flat, Sections 6–8 derive high-precision and two-error lower bounds in dimension $k$.
3. Under the forbidden-cube gap, Sections 9–14 compress replicated networks and tagged permutations.
4. Section 15 constructs an approximate identity on opposite coordinate rails, violating the **existing $k$-dimensional** lower bound.

No step located in this audit explicitly applies a $(k+1)$-dimensional lower bound before proving existence of that flat. This addresses one possible circularity; it does not verify every algorithmic or external premise in the induction.

The key imported machinery within this induction includes Geom's six-point CAT(0) inequality and slot assignment (pp41–43), nonlinear graph expansion under cube exclusion (pp42–43), sparse compaction and sorting (p50), local coordinate splitting (p56), and the routing/diagonal construction architecture (pp53–74). ATG explains the changes for modular errors, including why the required CAT(0) and cube-exclusion hypotheses persist.

## 4. Two-error lower bounds

### Theorem 2.1: one flattening, p6

For a fixed cut of a product of shared labels, let the target flattening rank be $r$. If

$$
Y=Z+G+E,\quad Z\in2^{-b}\mathbb Z,\quad G\in2^q\mathbb Z,
\quad\|E\|_F\le\epsilon\|Y\|_F,\quad0\le\epsilon<1,
$$

then the flattening rank $R$ of $Z$ satisfies

$$
R\ge(1-\epsilon^2)r\,
\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
$$

The proof uses an averaged identity block, the count of singular values surviving a small Frobenius perturbation, and a nonzero minor whose divisibility lower bound conflicts with a determinant upper bound. This proof was checked locally. It does not need the modular-flat theorem.

### Theorem 6.1 / Lemma 6.2: pp18–22

At scale $m$, the target is a shared-label product on a **fixed** terminal set with $O(m)$ total bits and value $w_m$. If an approximant with spectral bound $c_m$ has absolute entry error $2^{-\omega(m)}$, then $c_m\ge w_m-o(m)$.

For the mixed-error version, fix an even radix $D$, let both precision rates be $\lambda_m m$, with $\lambda_m\to\infty$, and let $D^{h_m}N_m$ be integral for the small error. Then

$$
c_m+\Delta(S)\log_2(2+h_m)\ge w_m-o(m).
$$

The denominator term is substantive. Lemma 6.2 fixes a sufficiently large block length **before** sending its repetition exponent to infinity. Constants in the repeated local restrictions may depend on that fixed block. The correction-history cost is bounded by the exponential of approximately $b\log_2(2+h_n)$, and an auxiliary diagonal pays for it. Reading the limits in the opposite order would be invalid.

### Theorem 8.1 and Theorem 1.1: pp27–33, p3

For $Y=Z+L+G$, fixed even $D$, $Z\in D^{-B}\mathbb Z$, $G\in D^Q\mathbb Z$, set

$$
\alpha=\log_2(1+3\|L\|_F/\|Y\|_F),\quad
\beta=B/(B+Q),\quad \theta=1-\alpha-\beta.
$$

If $\theta>0$,

$$
\theta(w(Y)-P_k(Z))
\le \alpha K_L+\beta K_G+\Delta(S)h(\theta,\alpha,\beta),
\quad K_A=\max(0,P_k(A)-w(Y)).
$$

Theorem 8.1 assumes a modular $k$-flat. Theorem 1.1 removes that assumption in dimension two after Theorem 5.8, and replaces both $K_A$ by a format bound:

$$
(1-\alpha-\beta)(P(Y)-P(Z))
\le (\alpha+\beta)\operatorname{diam}(S)\log_2D_Y+\Delta(S)\log_2 3.
$$

Here $D_Y$ counts **all entries, including zero entries**. The parenthesis around the complete difference on the left was checked visually on p3. One must not silently substitute the number of nonzero entries.

The proof uses $t=R^3$ parallel copies in a lattice box of side $R$. The volume is $n=tR^r$, while the boundary scale is $N=tR^{r-1}$. Fixed cutoffs $l>\alpha$, $u>\beta$, with $l+u<1$, are chosen before $R\to\infty$. All poles, probe wires and mesh parameters are fixed before that limit. The decisive error ordering is:

- Expand first in $L$ and $Y-L$, keeping $Z+G=Y-L$ together for the norm bound.
- Remove terms with many $L$ factors using randomized signed permutations and a mean-square estimate.
- Only then expand the remaining $Z+G$ factors and remove terms with many $G$ factors by divisibility.

Bounding the norm of $G$ or expanding mixed errors without this ordering would not reproduce the theorem. Lemma 7.1's boundary maps are integral, so they preserve divisibility and add only $2^{O(N)}$ to absolute-error amplification.

Corollary 1.2, p3, applies to a **fixed** $Y$, powers $n$, $b_n/q_n\to0$, and relative norm error tending to zero. It gives $\liminf P(Z_n)/n\ge w(Y)$. No uniform control of a varying target family follows without checking its scale/format losses separately.

### Opposite rails: Corollary 8.5, p33

For $E$ binary wires joining $-e_j$ to $e_j$, an approximant of denominator exponent $B$, entry error at most $2^{-4E}$, and divisible error in $2^{4E}\mathbb Z$, satisfies

$$
P_k(Z)\ge2E-O_k(1+\log_2(1+B/E))
$$

provided $\log_2(B+1)=o(E)$. In Section 15 the construction gives $B\le Eh^{O(1)}$, $E=2^{h+o(h)}$, and errors much smaller than required. Therefore its loss is $O(\log h)$, whereas the purported compression gain is a fixed positive multiple of $E$. The final contradiction's scale comparison is sound conditional on the earlier construction.

## 5. Number-field transfer: exact scope

### Common conventions, pp75–79

The scale is $J\to\infty$. A quantity called `poly` is bounded by a fixed power of $J$, with exponents independent of auxiliary tensor-power choices. $P$ is superpolynomial in $J$, with $\log P\le\mathrm{poly}$. The target $X$ is a product of shared indices with $1\le\Delta(S)\le3$ and $\log D_X\le\mathrm{poly}$.

For $K$, require $\log[K:\mathbb Q]\le\mathrm{poly}$ and $\log|\operatorname{disc}K|^{1/[K:\mathbb Q]}\le\mathrm{poly}$. Place weights are normalized local degrees. Size is the maximum archimedean positive logarithmic entry size plus the weighted finite-place joint-denominator contribution, not a sum of independent denominators for individual entries.

Definition 16.1, p76: a certificate is an integer polynomial tensor $\Phi$ with $V=\Phi(z)$ and

$$
P(\Phi(z'))\le u\quad\textbf{for every complex parameter assignment }z'.
$$

Degrees and logarithmic coefficient $\ell^1$ norms are polynomial in $J$; positive logarithms of the specified parameters are at most $2^{\mathrm{poly}}$. This is a global algebraic-family bound, stronger than a pointwise small value at the chosen tensor.

Lemma 16.2, pp77–78, uses $t=\lceil J^B\rceil$ for arbitrary fixed positive integer $B$, with all prescribed polynomial exponents uniform in $B$. It sets $q=\lfloor P^{1/10}\rfloor$, rounds to $s=\lceil2^{J^C}\rceil$ binary places, and truncates Laurent exponents at $-\lceil P^{1/20}\rceil$. The constant $C$ is fixed before varying $B$. The displayed exponential $2^{J^C}$ was checked visually. This is feasible because the exponential in $J^C$ eventually dominates any fixed polynomial in $J,t$; the interpolation loss is only logarithmic in $s$.

### Theorem 16.4, pp79–81

Let $1/\mathrm{poly}\le g=o(1)$, $P\le H\le2^{\mathrm{poly}}$. It excludes a sequence of tensors $T$ of size at most $H$ satisfying all of:

1. Every complex embedding $\sigma(T)$ has a certificate of bound $w+1$.
2. One distinguished embedding approximates $X$ in Frobenius norm to $2^{-P^{1/5}}$.
3. Archimedean places of total weight $\rho>0$, excluding the distinguished place, admit $Q$-bit approximants with certificates $w-g$, with $Q\le2^{\mathrm{poly}}$ and $\rho Q\ge H/g^4$.

The alternate special-place input is an integral $Y\equiv X\pmod{2^q}$ with certificate $w+1$, $\|Y\|_F\le2^{H_0}$, and $\|\iota(T)-Y\|_F\le2^{-H_0/g^4}$, for $P\le H_0\le H$.

The trace multiplier uses geometry-of-numbers covering (Lemma 16.3) to make the distinguished contribution near one, the other ordinary archimedean contributions tiny, and the selected contributions payable by the certificate gap. Both conjugate embeddings at a complex special place must be counted; the target multiplier is $1/[K_\iota:\mathbb R]$.

### Theorem 16.7, pp81–85

The parameter space is fixed: a geometrically integral affine variety over fixed $K_0$, a generic point in a fixed finite extension of $\mathbb Q_p$, and a chart $F(a,b)=0$, $d(a)\ne0$, with $F$ monic in $b$ and its discriminant inverted. Complex base polydiscs are fixed, compact and away from this discriminant locus.

Require $P\le H\le P\,\mathrm{poly}$, $Q/P$ superpolynomial, and $\log Q\le\mathrm{poly}$. In addition to the size and special-place approximation:

- The selected finite places have total weight at least $1/\mathrm{poly}$, and each has $h_v(T)\le H$.
- Each local polynomial $F_v$ has degree at most $P$, joint coefficient size at most $Q\,\mathrm{poly}$, and approximates $T$ to $Q$ bits at the prescribed local point.
- For arbitrarily large **fixed** $C$, eventually in $J$, each $v$ and every complex embedding admit a subset of at least half the fixed base measure on **every sheet** of which $\sigma(F_v)$ has $QJ^C$-bit approximants of certificate bound $w-g$.
- The polynomials, gap and all certificate bounds are independent of $C$. The good subset may depend on $C$.

The proof leaves coefficient tensors over $K$ unchanged, lifts only scalar coefficients at finite places, then recovers coefficient tensors from complex values by Vandermonde interpolation on all sheets and positive-measure polynomial interpolation. Omitting every-sheet control, uniform certificate bounds or the distinction between coefficient tensors and scalar lifts would break the supplied argument.

Theorem 16.5 and Corollary 16.8 give corresponding one-flattening versions using Theorem 2.1 instead of modular flats. Corollary 16.9 gives a line-only version using the modular line.

## 6. Gaussian code formula used by ERH

Theorem A.1, pp92–96: for a finite abelian subgroup $C\le\prod_{j\in J}A_j$, its zero-one tensor $T_C$, any field $F$, any whole ordinary Euclidean spectral flat, and any placement $x_j$,

$$
H(T_C;x)=\frac{\sqrt{2\pi}}2\mathbb E_g
\int_{\mathbb R}\log_2 r_{T_C}(\{j:g\cdot x_j>t\})\,dt,
\quad g\sim N(0,I),
$$

where

$$
r_{T_C}(S)=\frac{|\pi_SC|\,|\pi_{S^c}C|}{|C|}.
$$

Affine translates of the code have the same formula. Natural-log units multiply $H$ by $\ln2$, or replace $\log_2$ by $\ln$ inside the integral without altering the prefactor. No characteristic restriction such as $\operatorname{char}F\nmid|C|$ is imposed.

The field-independent cut-rank equality follows from disjoint all-ones blocks, each of rank one in every field. The geometric equality additionally uses:

1. Segment extrusion (A.2): chained code tensors yield a long whole-codeword wire and independent difference codes.
2. Simultaneous triangularization of commuting translations over an algebraic closure, followed by diagonal degeneration. This works even when translations are not diagonalizable in positive characteristic.
3. Extension of multiplicative characters to the ambient finite abelian product, then local cancellation of those characters.
4. Successive digits determined by individual symbols (A.4), whose joint digits independently parameterize the code.
5. Zonotope directions and dominated convergence localize the copying costs, producing matching gather/distribute inequalities (A.5).

Only ordinary spectral geometry is needed for this appendix. The all-field statement relies on scalar extension and degeneration closure; it cannot be proved by assuming a characteristic-zero Fourier basis in all fields.

## 7. Scored exterior powers

Theorem B.1, pp97–103, fixes a spanning list of columns $v_i$, locations $x_i$, scores $t_i$, a field, and a whole ordinary Euclidean spectral flat. Let $M_n$ be the maximal degree-sector spectral value plus score, in natural-log units. Then

$$
F=\lim_{n\to\infty}M_n/n
=\mathbb E\max_{B\text{ a column basis}}\sum_{i\in B}(t_i+x_i\cdot Z),
\quad 0\le nF-M_n\le s\Delta_x\ln(n+1).
$$

The same rotationally invariant vector $Z$ appears in **all** weights, and each unit projection has logistic tail $(1+e^u)^{-1}$. Replacing it by independent random weights changes the theorem. The paper constructs the law through a normal scale mixture and supplies its characteristic function. The finite error is from local degree-sector splitting and the ordinary sum law; the limit identification uses span/submodularity, segment additivity, Hahn–Banach/Riesz, and matroid threshold ranks.

## Conclusion for the proposed path

The attached proposal correctly labels its closure as dependent on external tensor theorems. ATG does not itself supply the proposed Mellin/Perron estimate or the source-specific covariance coercivity. It supplies parts of the external chain through ACH and ERH. The present audit found no concrete contradiction in its live local interfaces and no direct induction circularity, but it does not convert the modular-flat construction or Geom into independently kernel-verified facts. Any final closure ledger should retain those exact mathematical dependencies.
