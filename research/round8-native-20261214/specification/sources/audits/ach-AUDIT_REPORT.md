# ACH audit and its relevance to closing the proposed upper bound

## Finding

I found **no concrete counterexample or fatal interface gap** in ACH Theorem A.1, the common-functional passage in ERH Theorem 4.2, or the residue construction in ERH Lemma 4.3. In particular, two plausible objections do not survive reading the actual proofs: the restriction of ACH to totally imaginary fields is explicitly handled in ERH, and the same H/J pair can be fixed before the tensor family varies with scale.

This finding is narrower than a certification of the entire 218-page paper. All pages were read, but the long new geometric and analytic constructions have not been independently formalized or reconstructed from first principles. The argument still uses the external Geom paper and other stated dependencies. I do not claim that the user's upper bound, RH, or the whole proposed path has been closed by this audit alone.

## What the full paper actually builds

The paper has two substantial layers. Part I, pp. 5–97, first builds the adelic tensor functional H and local distributions P_v (A), then an associated metric of clouds and universal thermal templates (B), and finally complex interpolation and a transport energy compatible with that metric (C). Part II, pp. 98–215, constructs finite-group quotient operations and macroscopic objects (D), controlled real changes of basis on binary registers (E), elliptic Hodge lines (F), Hodge filtration grids (G), and the arithmetic comparison selecting matching states in two packets of embeddings (H).

Section A is the essential input to the ERH proof route being used here. The much longer B–H development is not an implicit hypothesis of Theorem A.1. Conversely, citing H.1 as a general-purpose comparison without its arithmetic and height assumptions would overstate what it proves.

### Section A dependency chain

The modular tensor preorder in A2 keeps seed blocks bounded while tensor powers grow and tracks the high divisibility and low archimedean error components. Spectral characterization and extension yield a modular geometric model. The minimal homogeneous CAT(0) plane and its local smoothing are used to forbid a strict averaged spectral deficit. The square construction in A4 has boundary and scaffold costs below its bulk scale. A5 retains a fixed tensor gap and uses a finitely generated cone to control decompositions. A6 performs the arithmetic lift-and-trace step, including simultaneous finite-place congruences, controlled archimedean lifts, and dyadic rounding only after the high-order error is fixed.

The local envelope in A7 produces a subadditive extremal value; supporting functionals recover additive local candidates. A8 proves the product lower bound and shared-label saturation, including the archimedean λ/2 term. The simultaneous-selection argument is compact convex separation over distributions. A9 supplies coefficient continuity, completion to K_v, stationarity and archimedean plurisubharmonicity. A10 derives the Frobenius bridge (A.12) from two-gate operations and movement bounds.

No step in that read exposed an explicit contradiction. It remains a demanding proof with nontrivial external inputs; “no gap identified” is the honest status, not “fully verified.” The precise theorem interface and external-dependency boundary are in `THEOREM_INTERFACE.md`.

### Sections B–G and the deferred rank-two proof

The cloud metric is obtained from distributions of relative logarithmic volume losses. It is not simply a norm on coefficient arrays. The CAT(0) structure, tensor-product geometry, universal Gaussian thermal templates, and complex interpolation are proved in sequence. The later finite-group and binary-register constructions retain localization and carry errors. The full-band object and a fixed finite-band residue are treated separately in E8; nonintegral changes of basis require explicit margins.

F constructs elliptic activation lines by phase testing and theta-function comparison. G constructs the Hodge grid from adjacent rank-two pieces and transports its filtration. A reference in G to the rank-two propagation argument later proved in H5 could appear circular on a superficial reading. H5 explicitly treats a two-node field on the appropriate punctured line using the earlier H2–H4 machinery; it does not assume the completed G grid-resolution theorem. I did not identify a dependency cycle there.

### H.1's selection problem

H.1 is the most conspicuous place where a careless summary could reverse quantifiers. Its assertion is a per-k selection of one embedding in each packet and common thermal/grid/phase data, for all tests in a bounded list, with an ultrafilter limit. The universal size assertion has different quantifiers. The admissibility conditions include a controlled spread, monodromy-spanning arithmetic Hodge data, controlled arcs and heights, positive packet mass, and the explicit smallness condition

\[
1+\log k+h_b+A=o(\delta S).
\]

H9 bounds a mean shortfall from one deterministic coefficient target for all relevant local readings. H10 does not assume that independent good choices happen to match. It constructs a common probability space for success indicators at every dyadic replica count, obtains infinitely many successes with positive probability, chooses a point in the full-measure support, and diagonalizes it together with the probability-one template conditions. At that stage it fixes the embeddings and thermal data. It then constructs the fields, chooses the calibration parameter from a sufficiently rich surviving range, and chooses a large successful replica number. The table on p. 213 records this order.

I checked this logic against the possible objection that calibration might determine choices already discarded by selection. The published diagonal range and unbounded successful replica set address that objection. No assumption of independence between success events is used or needed. A complete independent verification would still require reconstructing all the uniform estimates feeding H9/H10.

## The critical common-functional questions

### Does A.1 choose H after seeing the tensor?

No. Its quantifiers choose H once over a fixed totally imaginary K, before λ and before every tensor. Local distributions may depend on λ and v. Their supported functionals obey the upper bound for every tensor. The expectation lower bound is simultaneous for the distributions.

It would be an error to replace that last statement by a single deterministic local family realizing every lower bound. ERH does not do so. It uses a supremum B_v over all admissible local functionals, and states explicitly that different tensors may need different local witnesses. Any claimed finite-place saving must hold for every admissible local functional.

### Does F=Q violate the totally imaginary hypothesis?

No. ERH pp. 29–30 gives the missing-looking bridge. A finite collection of constraints is embedded in a totally imaginary compositum obtained by adjoining i. Local norms and integral contraction rules restrict correctly, and the local weights over v sum to its original weight. Each tensor/place lower-bound constraint may choose its own witness from the supported local functionals. Those witnesses each retain the upper bound on all tensors over the smaller field. Compactness of all functional coordinates supplies a single H over \(\overline{\mathbb Q}\) and all required witnesses. This also addresses later field extensions.

### Can the same J survive later field and tensor choices?

Yes, within the printed scope. ERH Lemma 4.3 associates J to any one admissible P at the chosen split prime. Integral lifts with the same reduction differ by a tensor whose coincident-point value is strictly negative. The soft direct-sum estimate makes their scaled values differ by o(a), so the initial slope is lift-independent. ERH then fixes this P and J once. Later uses of the adelic supremum may vary their other P witnesses, but the reduction inequality for integral tensors over the original K retains the same H/J pair. ERH p. 33 repeats this setup before its scale-dependent family.

Changing labels, numbers of lanes, placements or weights with scale therefore is not itself a quantifier defect. Uniform height, width, regularity and prime-band hypotheses remain separate requirements. Those must be verified for the actual family and cannot be supplied by the existence of H/J.

## What this says about the attached proposed path

The proposal's overall route is conditional on the cited tensor results: prove the elementary and analytic translation from the desired energy bound to a zeta-zero statement, use the Bridge's tensor comparison to exclude the remaining zero range, and return to the energy bound. ACH supports the first interface in the tensor portion, through A.1 and ERH 4.2/4.3. It does not directly prove the proposed Mellin identity, a Perron estimate, Gram coercivity, or the resulting energy exponent.

I read the pinned Bridge in full. Its decisive family uses the same fixed H and residue J for the geometric lower bound and arithmetic upper bound. Its random band construction claims one band valid uniformly over a predetermined list covering every possible transition, so the scale used later may be selected adaptively. Replacing that uniform construction by separate choices at each scale would be a genuine gap; the printed Bridge does not make that replacement. The parent/ERH audit owns verification of the quantitative band construction and remaining analytic inputs.

The correct repaired quantifier order, if one is writing a standalone proof, is:

1. Choose the fixed numerical margin and a sufficiently large admissible prime q.
2. Choose the global H using ERH 4.2; choose one local P at the split prime and obtain its J by 4.3.
3. Construct a regular prime band with the required uniform property for the whole permissible scale set.
4. Construct the admissible geometric tensor family with this same H/J pair.
5. Apply the arithmetic upper bound to every such family, keeping the family and band hypotheses visible.
6. Compare the upper and lower bounds, then invoke the independently justified analytic translation back to the requested energy statement.

This is a clarification of the existing interface, not a new proof of its external theorems.

## Remaining verification boundary

The external Geom theory is a material dependency of the minimal plane and geometric tensor calculations. It is not one of the three attachments. The ATG agent separately audited that attachment and its code-cut formulas, conditional on their geometric input. Neither the existence of an official repository nor a formal comparator for a restricted endpoint is a machine check of all general ACH/ATG claims. No such machine verification was performed here.

The audit therefore supports a carefully attributed **conditional closure using the cited tensor theorems**, if the parent confirms the other analytic and combinatorial steps. It does not support presenting the entire result as an independently verified new proof of RH. Any final statement should make the source dependency and the exact scope of any Encabulator certificate explicit.

## Artifacts

- `READ_COVERAGE.md`: full page coverage and rendered-page ledger.
- `THEOREM_INTERFACE.md`: exact hypotheses, quantifiers, normalizations and transport into ERH.
- `CLAIMS.json`: machine-readable findings and confidence boundaries.
- `WORKING_NOTES.md`: detailed reading notes retained as intermediate evidence.
- `rendered/`: the ten visually checked critical pages.
