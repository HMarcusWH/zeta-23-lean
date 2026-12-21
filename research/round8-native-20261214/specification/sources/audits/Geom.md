# Focused audit of the external Geom dependency

## Result and scope

The fourth source required by the three attached papers is *Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026. Its TeX sources were retrieved from the official `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The retrieval record `FETCH_RECEIPT.json` records exact Git blob matches. Provenance identifies the source being assessed; it does not certify its mathematical claims.

**No concrete counterexample, circular dependency, or incompatible hypothesis was found in the focused extension and curvature chain used by ERH.** That chain is considerably more than an invocation of an unnamed geometric principle: the source supplies proofs of strict comparison, preservation under scalar extension, exact insertion of parties, joint convexity, a characteristic-independent crossing decomposition, norm rigidity, CAT(0) completion, and the mean-width law. These proofs were read and their principal limiting and algebraic mechanisms examined.

This is a focused audit, not an independent certification of every theorem in Geom. The following complete files were read: `main.tex`, `prices.tex`, `curvature.tex`, `crossing-appendix.tex`, `ew.tex`, and `hilbert.tex`. The later construction of spectral Euclidean flats over every field, including the compressor, descent and diagonal modules, was not independently audited here. Those additional premises must remain visible wherever they are imported. No upstream Lean build or formal adapter was compiled in this audit.

## Exact interfaces and their uses

The theorem numbers below follow the source's section numbering. TeX labels are supplied as stable locators.

| Source interface | Hypotheses and conclusion | Role in the attached papers |
|---|---|---|
| Lemma 2.1, `lem:spectral-closure` | For a fixed finite tensor format and placement, an upper bound on the prices of every nonzero member of a set also holds on every nonzero point of its Zariski closure. Geometric closure is taken over an algebraically closed field. | ERH finite-label revelation and Laurent degenerations; ATG also uses degeneration arguments. |
| Lemma 2.2, `lem:spectral-comparison` | For nonzero tensors $X,Y$, strict $F(X)<F(Y)$ for every spectral point implies one integer $K\ge1$ such that $X^{\otimes m}\le K Y^{\otimes m}$ for every $m\ge1$. | Simultaneous spectral prescriptions, exact extension and ERH's reflected-strip construction. Strictness is essential. |
| Lemma 2.3, `lem:comparison` | For a field extension $k\subseteq K$, the possible simultaneous spectral values on all tensors over $k$ are unchanged by extension to $K$. | ERH's algebraic closure and coefficient extensions preserve the already chosen functional values. |
| Theorem 3.1, `thm:extension` | A spectral point on old parties extends to a new party at prescribed distances $\lambda_a,\lambda_b\ge0$, with $\lambda_a+\lambda_b=d(a,b)$, preserving the old tensor evaluations. It also supplies the stated weighted star minimum. | Exact midpoint insertion rather than an arbitrary change of the old price system. |
| Proposition 3.3, `prop:joint-convexity` | If each new position lies on its prescribed interval, the tensor price is bounded by the expectation over **any** coupling of endpoint choices with those marginals. | Coupled placement convexity; stronger than separate convexity alone. |
| Corollary 3.4, `cor:spectral-geodesic` | Every spectral space embeds, preserving all prices, into a complete uniquely geodesic spectral space; tensor prices satisfy joint convexity and wires satisfy the Busemann inequality. | Supplies a genuine geometric extension while retaining previously fixed values. |
| Theorem 4.1, `thm:crossing` | For $t,u>0$, $S=t^2+u^2$, and $-S<\delta<S$, a two-wire tensor has two crossing summands with rank exponents $\sqrt{S+\delta}$ and $\sqrt{S-\delta}$, up to $o(n)$. The construction and factorizations are integral. | Forces Euclidean norm rigidity in every characteristic. |
| Lemma 4.2, `lem:norm` | If finite configurations in an open region of a real normed plane can be realized, at a scale, as spectral wire metrics over one field, that norm is an inner-product norm. | Rules out non-Euclidean tangent sectors. |
| Theorem 4.3, `thm:geometry` | Every complete geodesic spectral space is CAT(0); every spectral space has a price-preserving Hadamard extension. | ERH mirror and reflected-strip argument; ACH uses the same curvature interface. |
| Proposition 5.2, `lem:submod` | Copying an existing common finite label to a new site costs the increment of the diagonal price, multiplied by the logarithm of the label size. | Common-label copy costs, also reproved in ERH's finite-read calculus. |
| Theorem 5.3, `thm:flatlaw` | On a Euclidean flat, the binary common-label price is $W(V)=\sqrt{2\pi}\,\mathbb E\max_{x\in V}\langle g,x-a\rangle$; a $q$-valued label costs $W(V)\log_2q$. | Planar half-perimeter normalization in ERH and ACH. |
| Theorem 6.1, `thm:hilbert` | **Assuming** spectral flats in every finite dimension over a field, there is a compatible isometry-invariant, homogeneous, jointly convex price system on every real Hilbert space over that field. | Records a separate flat-existence premise. It is not needed to re-create a plane already supplied by ERH's $H,J$. |

Geom uses base-two logarithms. Multiplying prices by $\log 2$ changes to the natural-log convention in ERH. The wire and common-label normalizations then agree. In particular the planar normalization is half the perimeter, not the perimeter and not an unscaled expected Gaussian maximum.

The ACH auditor independently located the direct Geom imports on ACH page 8: Lemma 2.2, Proposition 3.3, Corollary 3.4, and Theorems 4.3 and 5.3. ACH's starting modular Euclidean plane is instead imported from ATG Theorem 5.8 in dimension two. That latter flat-existence route is outside this focused Geom audit; the ATG audit records its interface. In particular, ATG proves Theorem 5.8 by its own induction through Sections 6–15, ending on page 74; it does not simply invoke a general Geom flat-existence theorem. ATG page 34 explicitly adapts Geom Sections 8–16. The recorded imports include Geom Lemma 12.2's six-point bound (ATG p. 41), Lemma 13.2 and Section 13.3's slot assignment (pp. 41–43), Proposition 11.2, Section 11.1 and Lemma 11.3's nonlinear expansion (pp. 42–43), Lemma 9.5's parallel-set coordinates (p. 56), Sections 9.1–9.5 and Proposition 9.3's probing/routing (pp. 53–61), and Sections 15–16's catalyst/descent/self-application (pp. 65–74). ATG Corollary 5.9 separately invokes Geom Theorem 6.1 after the modular-flat theorem. ATG Appendix A page 92 cites Geom Theorems 1.1 and 5.3 for ordinary Euclidean spectral geometry. These ordinary-flat premises differ from the modular-plane induction. The later combinatorial and compressor mechanisms are not certified by the focused extension/curvature reading reported here; see round8/atg/THEOREM_INTERFACE.md.

## Comparison, scalar extension and preservation of old data

Lemma 2.1 is not used as an unexplained continuity claim about arbitrary spectral functions. Its proof observes that a closure point's $n$-fold tensor power lies in the span of the $n$-fold powers of the original set. In a fixed format the dimension of that span grows polynomially in $n$. The ordinary-sum price bound adds only the logarithm of this polynomial. Division by $n$ and passage to the limit remove the loss. This also explains why the finite format is fixed before the power limit.

The strict-comparison proof constructs an ordered rational algebra from the tensor semiring and a cone generated by restrictions. Its order unit bounds the relevant fractions; separation and an extreme state produce a multiplicative spectral point. Compactness upgrades a strict comparison on all spectral points to a uniform multiplicative margin. Clearing denominators and reusing a fixed catalyst then give one integer $K$ for all powers. The source does not replace strict comparison with a non-strict inequality or allow $K$ to grow exponentially with the power.

The scalar-extension proof first fixes a power and the finitely many coefficients of its local maps. Those coefficients specialize to a finite field extension. A further tensor-power limit removes the finite basis-expansion cost; only afterwards does the original power tend to infinity. Reversing those limits would allow the extension degree to contaminate the exponent. The written proof uses the permissible order.

Exact insertion of a new party keeps all old spectral values in the prescribed target list. A compactness contradiction reduces failure to finitely many target monomials. Strict comparison then conflicts with a sharp contraction of balanced wire powers at the new party. The contraction on the upper side is allowed to be an arbitrary covector; it is not assumed to factor across direct-sum branches. Infinite extensions are built from finite extensions and bounded-coordinate limits.

Joint convexity is proved using exterior-algebra identities with integral coefficients. The proof controls a table of endpoint prices by successive splittings, rather than assuming independent endpoint choices. A fixed approximation depth is selected before the large tensor power, and the approximation tolerance is sent to zero afterwards. This is the point that permits any coupling with the required marginals. Repeated midpoint insertion and completion then preserve all existing prices; they do not choose a new functional each time an inequality is used.

## Why the curvature step is substantive

The source does not infer CAT(0) from Busemann convexity alone. It first proves the shifted crossing identity and uses it to force the parallelogram law on spectral normed planes.

The crossing appendix constructs the decomposition by exterior states, divided derivatives and an integral pairing matrix. Complete Wick matchings supply a determinant of binomial coefficients. Incomplete matchings have insufficient pole order and vanish after the indicated multiplication. Pascal-matrix minors and the energy downset give a unimodular pairing, so its inverse has integer entries. This is the mechanism allowing reduction in every characteristic; division by a determinant that could vanish modulo a prime is not required. State-count asymptotics supply the square-root rank exponents. The finite energy bounds justify coefficientwise formal products before limits are taken.

Norm rigidity chooses two crossing centers from dual norm derivatives. A failure of the parallelogram inequality would make both summands strictly cheaper than the target. The placement and a small positive displacement are fixed before the tensor-power parameter grows, so the $o(n)$ error and the ordinary-sum overhead cannot erase the strict linear saving. The shifted parameter $\delta$ is needed to balance the two estimates. Convexity extends the resulting dual inequality from smooth support points to the dual ball; applying it to sums and differences gives equality.

The CAT(0) proof then analyzes sectors between constant-speed geodesics. Busemann convexity makes affine subdivisions compatible, and local speeds define a seminorm. Rank-two sectors are Euclidean by norm rigidity. A tangent limit at a midpoint, with two opposite rays and a third ray, yields the squared midpoint inequality

\[
d(z,x)^2+d(z,y)^2\ge 2d(z,m)^2+\tfrac12d(x,y)^2.
\]

Dyadic interpolation gives the CAT(0) convexity inequality. This establishes the geometric premise required by ERH's reflected strip, subject to the supplied crossing and extension arguments. No replacement of the original tensor prices occurs in this extension chain.

## Mean width, reflection and the remaining boundary

The common-label proof uses two Laurent degenerations after scalar extension. The mean-width argument starts from diagonal monotonicity and a homogeneous limit, proves exact extrusion by a segment, and identifies triangle prices through tensor restrictions. A triangle-support-function density argument extends the result to general polytopes. The normalization gives the length of a segment and half the perimeter of a planar convex polygon. The original, potentially nonhomogeneous diagonal price is recovered by the source's scaling inequalities; only having a homogeneous limiting price would not have sufficed.

ERH Section 16 already starts with a plane carrying the fixed geometric $H$ or $J$. Its need is to preserve that plane and its prices while extending the space, unfolding pages, and taking a reflected strip. The audited strict-comparison, exact-extension, joint-convexity and curvature interfaces supply that kind of extension. The finite lane count can depend on all fixed geometric data, and ERH admissibility imposes no forbidden rate on that count. No circular use of ERH's desired lower bound was found in these Geom modules.

The Hilbert invariance theorem was also read. Its proof uses high-dimensional Gaussian embeddings to satisfy finitely many congruence comparisons, concentration with dimension-independent Lipschitz bounds, polar correction to an isometry, and compactness. Its explicit premise is the existence of spectral flats in every finite dimension. The source points forward to its later flat construction for that premise. This audit does not certify those later modules merely because their filenames were retrieved or because the conditional invariance argument was read.

Accordingly, the external dependency is now identified and substantially inspected, rather than missing. The accurate conclusion remains: no concrete defect was located in the focused chain; the conditional ERH/Bridge deduction has compatible inputs; full independent certification of the combined papers and their formal correspondence has not been established here.
