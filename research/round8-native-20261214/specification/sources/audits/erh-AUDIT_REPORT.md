# ERH manuscript audit — Round 8

## Assessment

All 145 pages of the attachment were read, and 10 decisive PDF pages were rendered and visually inspected. **No concrete fatal internal defect or counterexample was found.** The four printed interfaces invoked by the proposed route are mutually compatible. The long arithmetic and geometric constructions have an explicit chain reaching the claimed contradiction. This is a detailed reading and local proof audit, not formal certification of every proof or external theorem.

The pinned bridge supplies the rational regular-data hypotheses in the required order, so the proposed route closes the requested upper **conditional on the imported tensor theorems**. It does not derive that upper by native spectral estimates alone. The attached title or attribution was not assumed to establish correctness. The independent source manifest reports that the exact attached PDF bytes match the pinned official repository; mathematical correctness and formal correspondence are separate questions.

The three attachments are not self-contained. ERH uses [Geom], *Euclidean geometry in the asymptotic spectrum of tensors*, particularly strict comparison, field extension, geodesic extension and curvature. That fourth source was retrieved; the completed focused audit is recorded in `round8/geom/DEPENDENCY_AUDIT.md`. Reading these dependencies does not reproduce an upstream Lean build.

## Exact imported statements

Theorem 4.2 (PDF pp. 29–30) supplies one H on tensors over Qbar **before** the number field, parameter λ and tensor are chosen. Every local P included in B_v(T) must satisfy the comparison on every tensor over its field. The global product inequality involves the supremum B_v(T), not one simultaneously maximizing P for all T. Its proof uses ACH A.1, restricts totally imaginary fields, chooses witnesses separately for each tensor inequality, and takes a compactness limit over composita. This is compatible with ACH's expected product inequality; it does not demand an unjustified simultaneous random lower bound.

Lemma 4.3 (pp. 30–31) fixes J from any such P at the split place (α), by the derivative of P under placement dilation to zero. Differences of integral lifts have strictly negative coalesced valuation; the soft-sum bound makes their discrepancy o(a). Thus J(reduction T)≤P(T)≤H(T). The same J is retained even when other local functionals or comparison fields change later.

Theorem 5.5 (p. 36) applies to **every** admissible family for the common H,J under prime excess and gives e(T)≤o(1). Theorem 5.6 (p. 36) produces **some** admissible family for every such H,J, using only regular bands, with

\[
e(T)\ge (\Delta\log q/100)\lfloor\sqrt{\log m}\rfloor-o(\sqrt{\log m}),\qquad
\Delta=\tfrac12\int_2^3(1+t^2)^{-3/2}\,dt>0.
\]

The threshold for q is chosen before the bands; the large-X threshold may depend on their fixed regularity constants (p. 37). The contradiction uses the same data, functionals, tensor, lane count and low-copy allowance on both sides. The attached statements and pinned bridge respect this requirement. See `THEOREM_INTERFACE.md` and `BRIDGE_INTERFACE_AUDIT.md` for exact requirements.

## Dependency map

| Output | Main chain | Audit scope |
|---|---|---|
|Native prime excess|Explicit formula 3.8, weighted excess 3.5, common fundamental-domain rounding (pp. 19–26)|Read; no concrete uniformity defect found; bridge supplies an independent rational replacement.|
|Common H,J|ACH A.1 → 4.2 compactness → 4.3 derivative (pp. 29–31)|Exact local argument and quantifiers checked; ACH separately audited.|
|Finite reads|Geom closure/field extension → 6.1 → 6.3 → 6.5 Witt interpolation → 6.6 (pp. 37–44)|Mechanisms inspected; external premises identified.|
|Pressure comparison|Bose formula 7.8 →mask 7.12 →Dwork 9.2 →envelopes 9.4 (pp. 44–69)|Local identities and limit order inspected.|
|Arithmetic 5.5|Virtual transfer 10.1 →common-sector activation 11.2 →sensor stages 12.1–12.2 →exact-label catalyst 12.3 (pp. 69–83)|All sections read; principal tensor and limit-order hazards checked.|
|Geometric 5.6|Mirror 16.1 →filtered powers 17.1 and high digits 20.1 →full digits 13.2 →assembly 14.3 (pp. 86–142)|All sections read; coupled tag/free-read models and carry budgets inspected.|
|Short intervals|Main theorem →Appendix A (pp. 142–144)|Downstream consequence, not circular input.|

## Arithmetic proof: decisive checks

The order of limits is explicit. First fix X and all finite tensor data; form sector pressures; let t→∞ along one fixed ultrafilter; only afterwards differentiate limiting pressure in intercepts or let comparison parameter c↓0 (pp. 73–77). Large-X uniform estimates enter later. This permits finite prime and mask lists whose sizes depend badly on fixed X.

The congruence is modulo p, not just the maximal ideal. In Section 10 the place is unramified and π has not yet been adjoined, so R_v/pR_v is the residue field used in the quotient. Section 11 adjoins π^(p−1)=−p after certificates are obtained, preserving divisibility by p. Common H makes the chosen sector unchanged by that extension.

The Dwork slope is d_p=(p−1)/p² (p. 66). At j=2 the coefficient estimate is tight; subsequent differences are positive. The requirement m<p ensures n d_p<1 when a p-multiple terminates a certificate. One exact slope identity was replayed by the Encabulator.

Theorem 10.1 retains every product splitting, including the 0+0 exception. Its compactification records every linear coordinate. Finite cuts have arbitrarily small integral expense; a limit of failing programs yields a virtual algebra. Common angular cells recover the product rule, without a countability assumption (pp. 71–73).

Theorem 11.2 uses one characteristic-zero sector at every selected finite place. Auxiliary programs bound pressures but never enter that sector. Unselected finite contributions are nonpositive by integrality. The supremum over P is taken before the limiting scale, using a uniform error. Near-optimal sectors are chosen independently of c before c→0 (p. 77). Thus no incompatible savings are added.

Stage 1 in Section 12 uses the prime excess on a common dilation band, with surplus m^ξ. Stages 2/3 use unconditional fixed-field Chebotarev at arbitrarily small scales after earlier finite data are fixed. They do not use Appendix A or a uniform short-interval theorem. The low expense n m^(2+60ξ) is o(nX), because (2+60ξ)(1/2−δ)<1.

Section 12.3 distinguishes exact output labels before reduction. An auxiliary split prime ℓ with logℓ≈m² distinguishes an exp(O(m)) box. A common interpolation index over B=m³ copies recovers exact output labels in characteristic zero; only then are coefficients reduced at (α). Identifying output values modulo α earlier would invalidate the result, but the proof does not do that.

## Geometric proof: decisive checks

Definition 13.1 and assembly 14.6 include both loss under reduction and unused low-copy allowance. A large increment over T_low alone would not prove the lower bound. The output has m+A digits, A=floor(sqrt(logm)); the sharing modulus has N=floor(m^(1+2ξ)) digits. Three precision blocks make total digit errors o(1) and the carry log-cardinality o(A) (pp. 93–94). A common lane count is obtained by replication; n is unrestricted.

Section 16's mirror argument is substantive. It uses simultaneous spectral prescriptions, strict comparison and a geodesic CAT(0) extension to unfold two pages into a reflected strip. The finite lane count is chosen after all fixed geometric data, with no claimed convergence rate. This is allowed by admissibility. The external extension chain is the principal focused Geom obligation.

Section 18.3 does not equate a formal split variable with its Frobenius power. It uses a graded ideal of errors above one affine depth threshold, proves the filtered circuit equals the formal kth power in the quotient, then applies Frobenius to the genuine signal while retaining the formal remainder (p. 123). The common cD0 term is cancelled before the secant. Visually inspected (18.8) is cD0+cσ(D+−O(η))−O(B^-120): the O(η) term is multiplied by cσ. Misreading that parenthesis would manufacture a false large error.

Section 19 accounts for noncommutation after block truncation by ordered windows. Cancellation in one specified slot moves the original commuting letter to the appropriate end before truncation. Lemma 19.3 uses the explicit polynomial with multiplicity k at 0 and flatness k at 1. In Section 20 the tag model has an idempotent bit operator; the free-read model deliberately does not, because it shifts external degree levels. It uses only window cancellation. These two models are not conflated.

Each correction numerator has at least m bounded pads, while γ has size exp(Θ(m^ξ)); this beats k polylog(m), k≈m log³m. β_j clears all denominators because j≥N/2 and the total exponent spent in γ is o(N). The low-frequency budget reuses one low signal per common x-list entry, bit, window and dyadic interval; counting signals separately for every summand would destroy that bound. The reuse is explicit in 20.2.

A potential size objection was resolved: auxiliary splits in 20.7 may have huge ordinary holding polytopes. Definition 5.3 imposes QP bounds on **low signal data** K_i,S_i,etc., not on every ordinary leg. These auxiliary splits add no low signals and do not alter output integers; their increment errors are summable. Treating every auxiliary placement as QP would add an unstated hypothesis.

## Bridge, proposed path and actual machine evidence

`BRIDGE_INTERFACE_AUDIT.md` independently checks rational normalization, exact m=q^u/X=m^(1/a), fixed δ/q before failed R and bands, regular exponent 26, common trimmed prime-excess band, and the same H,J. No interface mismatch was found. The imported arithmetic tensor upper remains the source of the decisive arithmetic inequality; replacing native Lemma 3.3 does not make the route purely spectral.

The proposed energy exponent law is not supplied directly by 5.5. The separate analytic derivation connects the unchanged repaired parity energy to Θ. After importing Θ=1/2 through the tensor contradiction, that result gives the requested subpower upper. This report does not certify every step of the separate Möbius/Perron derivation.

The actual pinned Encabulator exact checker accepted 19 supplied ideal certificates: 15 finite bit-polynomial checks at k=2,3,4,6,8; 3 exact budget factorizations; and 1 Dwork slope identity. It rejected 19 perturbed witnesses and 19 targets shifted by 1. Fresh Node replays agreed, including a copied package path containing spaces invoked from outside that package. All 342 engine files match the original preserved pin audit, and all 84 runtime modules match the preserved archive. Receipts and hashes are in `controls/`.

These are finite algebraic interface checks, not autonomous proof search, a Lean proof, or a certification of the functional inequalities. No minimal failure witness is reported because no concrete failure was found. This work has not compiled an adapter between the printed bridge and the differently parameterized Lean endpoint, or independently rerun the upstream build. A claim of a new native RH proof would exceed the evidence.
