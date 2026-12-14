# Independent manual review of R3-05 candidate mathematics and source

**Status: manual mathematical/source review only. No Lean compilation, exact-type acceptance, transitive axiom audit or proof-closure qualification is supplied by this review.**

Reviewed candidate/fixture snapshots and their hashes are preserved in `manual_review_sources/` and `manual_review_identities.json`. The source baseline inspected for definitions was `9f62bf89b4e86adcdfea155c2322859bed000bdd`. This review made no edits to candidate files. The initial attempt to save this report failed before execution with an exec-server HTTP 502; the report was written after the environment returned online. No additional testing occurred for this review.

## Findings

1. A concrete literal-fixture precedence defect was found in the initial mesh fixture and reported. The author corrected it after candidate drafting, before any compilation, explicitly labelling that correction retrospective. Original incorrect bytes and corrected bytes are preserved. No actual Lean diagnostic is claimed.
2. No mathematical counterexample or source-scope error was found in the four signed-compensation statements on their stated hypotheses. The quantitative overhead bound is conservative. Its price hypothesis concerns **J**, and must not be silently inferred from an arbitrary **delta** index receipt.
3. No mathematical endpoint, ceiling, power-sign or constant defect was found in the six mesh/count statements. The actual arithmetic transport keeps every closed-window point and fixed-prime constant. The balanced conversion retains the absolute-tail assumption and the existing retained M51 selector.
4. None of these observations promotes an independent supplier, proves an optimal-index lower bound, or guarantees the candidate tactics elaborate.

## A. Signed aggregate compensation

Write d0=rowDim, n=w.n, k=z.k, ell=logB, B=budget and L=ell*B. The same actual selected prefix w and the same fixed M49 completion z supply

- n+k=d0;
- n >= (1-4/b^2)d0;
- |H| <= b^3, via the retained attributed `m49_raw_main_height_abs`;
- b <= L and b >= 1000 from actual source scale bounds;
- Q+kg >= 0 from the explicit definitions of m49Q, m49Beta and m49G.

Therefore k*b^2 <= 4*d0 and k*H <= k*b^3 <= 4*d0*b <= 4*d0*L. Since b^2 >= 16, k <= d0/4 and n >= 3*d0/4. The full non-index overhead satisfies

```text
(2*d0+n)*L + Q + k*g - k*H
  >= (n-2*d0)*L
  >= -(5/3)*n*L
  >= -(7/3)*n*L.
```

Thus the delivered coefficient 7/3 is a safe, weaker choice; no sign assumption on H, V or delta is required. The statement also handles n=0. This is a new lower bound on the actual negative completion contribution, and it does not merely repeat the old nonnegative-allocation obstruction.

Given S>=1 and ell>=64, (7/3)L <= ell^2*B*S. Hence the literal full signed budget and the explicit price condition

```text
r*E*log(535919) <= J
```

imply r*E*log(535919) <= 2*n*ell^2*B*S. The existing actual uniform-pivot bound applied at 2*S gives

```text
m*r <= 4*(18480*535919)*n*ell^5*S.
```

The conversion to the first-scale power estimate uses m >= x^(1/2) and ell=x^epsilon, yielding exponent 5*epsilon+sigma-1/2. Under 6*epsilon+sigma<eta<=1/2 and epsilon>0, that exponent is strictly below -epsilon. The eventual threshold is chosen before D, u, the selected prefix, its completion, V, delta and J. Rebase changes the second scale while retaining x and logB, so those quantifiers are consistent.

### Essential J versus delta scope

`served_signed_pivot_budget_bound` and its density/no-go successors assume a lower bound on **J**. `M49FixedCompletion` exposes an index sequence with total at most delta; it does not imply J>=delta. The full `RelaxedAggregateReceipt` likewise allows its short surplus J to incorporate the ordinary covolume and is not constrained by J>=delta.

The existing `S34Plus.SelectedPrefixAggregate.joint_aggregate_supply_of_selected_index` chooses the literal allocation J=2*delta. For that construction, if delta is the displayed uniform-price allocation with delta>=r*E*log p, nonnegativity of the displayed price gives J>=r*E*log p, as required. This is an explicit application check, not an implication from an arbitrary `D.IndexLe w.y delta` witness.

The sharp covolume choice can instead lead to J=2*delta-2*n*log d. The present Lean theorem does not automatically cover that choice. Any further corollary absorbing this gain needs its own demonstrated price inequality and same-family justification. This review does not certify a later paper-only corollary that was not among the snapshotted four declarations.

The theorem therefore rules out a specified uniformly priced selected-prefix/fixed-completion branch satisfying hprice. It does not rule out cheaper physical depths, arbitrary completions, arbitrary J, or the full relaxed supplier.

### Source and dependency limits

The retained raw-height arithmetic is expressly attributed to Alpoge/Claude/Anthropic, lsernau/grh-lean at the pinned upstream commit. The new proof uses that result rather than hiding it as a new independent estimate. The R2 uniform-pivot theorem is still uncompiled on this source; reuse is source-level mathematics, not inherited qualification. Imports and visible calls were reviewed; a full structural/type/value/instance closure was not exported.

The aggregate literal fixture matches the four candidate statement shapes on manual inspection, including explicit versus implicit V/delta and P binders, price premise, full signed expression and eventual quantifier order. No checked rigid comparison is claimed.

## B. Actual clipped-grid reduction

### Exact arithmetic transport

The baseline `primeError_eq_sum` identity uses a finite nonnegative ramp sum and subtracts log(x)/phi(M) plus a constant. For 0<x<=z choose A=ceil(z), so x,z<=A. Every ramp term increases from x to z because A/z<=A/x, the positive part is monotone and lambdaClass is nonnegative. The common constant cancels. This gives

```text
R_M(x) <= R_M(z) + (log z-log x)/phi(M).
```

This step is actual prime-error arithmetic; it does not assume continuity, an abstract oscillation estimate, a tail or a supplier. The candidates use only nonnegativity of A for the displayed division comparison; A is in fact positive because z>0.

For s<=1/2, z^(-1/2+s)<=x^(-1/2+s). Also log(z/x)<=(z-x)/x. If z-x<=D*x^(1/2+s), a sample bound with nonnegative C implies

```text
R_M(x) <= (C + D/phi(M))*x^(-1/2+s).
```

No separate nonnegativity hypothesis on D is necessary: x>0 and z-x>=0 already force D>=0 whenever the gap premise holds. The proof does not multiply an inequality by an unchecked negative factor.

### Complete closed-window coverage

For Y>=2 set h=Y^(1/2+s), U=Y^(3/2), N=ceil((U-Y)/h), and z_j=min(Y+j*h,U), with every integer index 0<=j<=N included. The forward direction samples only original window points.

For any x in [Y,U], choose j=ceil((x-Y)/h). Then

- 0<=j<=N by monotonicity of ceiling;
- x<=Y+j*h and x<=U, hence x<=z_j;
- z_j<=U by clipping;
- j<(x-Y)/h+1 gives z_j-x<h;
- because s>0, h<=x^(1/2+s).

The right-endpoint transport therefore covers every point of the original closed window with amplitude C+1/phi(18480). No interval extension is assumed. The lower endpoint uses j=0; the upper endpoint is reached by the clipped last index, including when the ratio is already an integer. Repeated clipped samples cannot create a gap.

The same Y works, and the changed constant is fixed independently of Y and the horizon B. The prime d and modulus 18480 never move inside the window.

### Grid-size bound

For any real s and Y>=1, the ratio (U-Y)/h is nonnegative. The standard natural-ceiling inequality yields

```text
N+1 < (U-Y)/h+2 <= Y^(1-s)+2.
```

Thus the source statement counts indices and is valid even beyond the small-tolerance application range. Distinct sample cardinality may be smaller because clipping can repeat the last point. The endpoint Y=1 is harmless: N=0 and the stated strict inequality holds.

### Balanced target and retained inputs

The new balanced/grid equivalence uses the existing `balanced_good_iff_pointwise_window_good`. Its balanced-to-pointwise direction retains the original actual M51 signed selector and polar arithmetic. Its converse uses the explicitly assumed `EighthPowerTail` at the second scale and chooses A_x=0 before all u. There is no illicit exchange of existential and universal quantifiers.

The supplier reduction retains a fixed per-prime tail family for allowed primes and uses the existing R2 small-tolerance equivalence. It rewrites the same prime subsets under CountRich; it does not reverse CountRich/MassInf, choose a prime after the horizon, supply a new population, or infer a tail from a generic moment condition. The tail family remains an external mathematical obligation, not a result of this candidate.

## C. Literal-fixture precedence defect and correction

Pinned runtime parser source declares the arrow parser with precedence 25 and the Iff notation with precedence 20. The relevant excerpts and full source hashes are in `manual_review_sources/Term_precedence.txt`, `Core_precedence.txt` and `manual_review_identities.json`.

Accordingly,

```text
hs -> ht -> P <-> Q
```

parses as

```text
(hs -> ht -> P) <-> Q
```

rather than the intended

```text
hs -> ht -> (P <-> Q).
```

The initial `ClippedGridExpected.lean` had this problem in `WindowGridEquivalence`, `BalancedGridEquivalence` and `SmallGridSupplier`. Their whole final equivalences are now parenthesized. The corrected file SHA-256 is `934459f0302741edaf3396915db207802c548e1498e2a0eb3357dded050caa31`. The original bytes survive as `ClippedGridExpected.precedence_original.lean.txt`.

The candidate theorem declarations use explicit hypothesis binders before their colon and did not have this scoping defect. The corrected fixture shapes match the candidate statements on manual inspection. The author labelled the correction retrospective after drafting, before any compilation. This review establishes a source-reading diagnosis and correction check only; it is not a recorded Lean elaboration failure or exact-type pass.

## Final disposition

After the fixture correction, this manual review found no further concrete mathematical defect in the snapshotted ten candidate roots. The substantive limits remain: explicit J pricing for the signed obstruction; retained raw-height arithmetic and unqualified R2 dependencies; explicit second-scale tail and retained M51 for balanced equivalence; missing actual CountRich grid population; and all formal qualification phases still pending.

`proof_acceptance=false`; `independent_supplier_admitted=false`.
