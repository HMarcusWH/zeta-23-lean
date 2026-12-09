# S34+ selected-index mathematical handback
## Evidence and scope
Date: 9 December 2026. Reviewed source baseline: 35de178dbbca5700ec884f368ec7849075a296fe.
This is mathematical source work and finite-control evidence. No new Lean declaration was compiled; the workspace went offline during the separate pinned compiler setup. No stock, axiom, dependency-closure, independent-repeat or alternate-kernel receipt is claimed here.

The original research was read, including [M48](https://docs.google.com/document/d/1trg5GdxfmvT9QrsWY-dSDplesYZtEqWI/edit), [B051](https://docs.google.com/document/d/16V7G-ElxHIlD-XwSFNGrrvof2j-6ITIpfy1q1quIBTM/edit), [B052](https://docs.google.com/document/d/1eCpW5CjpVDjRZYM0Trmoa7bsog4yYuL_Eq24FN-l61I/edit), [ST29](https://docs.google.com/document/d/1kvtSxzn6HtqQi3Umq6ZmbuAM2vafQOno/edit), [ST30](https://docs.google.com/document/d/1I30GuCEh7o6Lz6EtX4j9wOcU1rdXHDbV/edit), and [ST31](https://docs.google.com/document/d/1tCiWB5zLu2LFz61DU6SAyhO68Ul0mHpj/edit). These documents explicitly distinguish their generic algebra and conditional source joins from an independent supplier.

## 1. New quotient-pivot construction
Three full Lean theorem bodies were written in the new candidate ValuationQuotientPivots.lean:

- Zeta23.Step4Compression.Common.exists_irredundant_span_modulo
- Zeta23.Step4Compression.Common.independent_of_irredundant_span_modulo
- Zeta23.Step4Compression.Common.exists_irredundant_quotient_pivot_matrix

The first result holds over any commutative ring O. For a finite list y and an O-submodule N, it chooses a subset J of the original indices such that every original row is in span_O(y_J)+N and no selected row lies in span_O(the other selected rows)+N. Repeatedly remove a redundant index; the finite cardinality strictly decreases, and the covered module modulo N is preserved.

The second result assumes the valuation-subring ratio property: if b is nonzero and v(a)<=v(b), then a/b is in O. Any field dependence among the remaining rows has a coefficient of maximal valuation norm. Divide the dependence by that nonzero coefficient. Every new coefficient is integral, which contradicts irredundancy modulo N. Thus the quotient-pivot family is also independent over the ambient field.

The third result applies the existing block-triangular clearing-matrix theorem. For any factors b_j in O with b_j y_j in N, it gives an O-matrix A acting on the complete original row list, with
    det A = product_j b_j,
    every row of A*y in N.
Integral nonpivot rows and rows redundant modulo N are eliminated at determinant cost one. The factors can be chosen after the pivot set. No discrete valuation, principal ideal domain, finite freeness of N or Smith basis of N is assumed in these three candidate proofs.

This improves the actual selection operation in the baseline generic helper. The baseline exists_nonintegral_pivot_matrix first extracts a field-basis of the nonintegral original rows. Its span is the literal integral span of those rows, not their quotient modulo N. A selected M48 prefix is already field-independent, so there is no ambient linear dependence to exploit there. Integral relations between independent rows can nevertheless lower the local determinant cost.

### Exact example
For O=Z_(3), N=O^2, take
    y_1=(1/3,0), y_2=(1/3,1).
These two rows are independent over Q, and each requires an individual factor 3. Their difference is integral. The complete matrix
    A = [[3,0],[-1,1]]
has determinant 3 and sends the rows to (1,0),(0,1).
Charging the two original rows independently gives determinant 9. The quotient construction pays only determinant 3. This example is also optimal: an integral matrix with unit determinant has an integral inverse, which would otherwise imply that the original nonintegral rows were integral.

This is an improvement in the local algebra, not a proof of the required arithmetic bound. Minimal original-row generators may still overpay partial cancellation. For example
    y_1=(1/9,1/3), y_2=(1/9,0)
has individual-row cost 4 in exponent units but admits cost 3 using a transformed generator y_1-y_2. The generic generator-exponent receiver already permits such transformed generators. The exact small rational controls calculate and verify that cost.

## 2. How the new lemma applies to the actual selected prefix
For fixed P,D and one fixed w:M48SelectedPrefix D, then for each exceptional p, place iota and permitted multifold twist theta, use
    N = (integralForms iota).comap ((D.Theta theta).restrictScalars embValRing).
The new quotient-pivot theorem can be invoked with this N and exactly w.y. The local pivot subset and local clearing factors are allowed to depend on p,iota,theta. The original w, its rational scalar q, the selected translates and all ordinary covolume bounds remain fixed before these local choices.

Natural prime-power factors give the determinant p^(sum_j h_j). Under the actual normalization |p|_p=1/p the logarithmic price is
    price(p) = (sum_j h_j) * log p.
Omitting log p is incorrect. Individual factors in the generic theorem can also have nonintegral valuations; restricting to integer prime powers is a sufficient certificate, not an assertion that the actual value group is discrete or that these factors are optimal.

No theorem in this handback bounds the sum of those actual pivot exponents. The new local family selection must not be relabeled M48SelectedIndexSupply.

## 3. Reproduced served-prime negative control
The exact constants are d=9239, p=535919 and N0=18480. Direct integer computation verifies:

- both d and p are prime, by trial division through their square roots;
- p+1=29*N0, so -p is the identity modulo N0;
- p mod d=57 and 57^4619 mod d=9238, certifying the nonsquare Legendre value;
- N0*p=9,903,783,120 < 64^6=68,719,476,736.

The actual source's large-scale bounds provide p<x1 and m>p+1, so p is not short and its order-one class makes it served. These scale statements are read from the source theorem, not instantiated by the finite controls.

Write L=logB, B=budget=f*a*L^3, C=m*collisionSum(p,empty), and ell=loss(p). Every top already collides at exponent one. Since f<=card(tops)*N0 and m>=L^50, the integer margin above yields
    C > L^41 * B.
At this prime the unmarked and retained exponents are
    u=ceil(C+ell-gain), r=floor(3*ell-gain).
The hybrid exponent is at most r, hence its nonnegative clearance h satisfies
    h >= C-2*ell > (L^41-1)*B,
using 3*ell*log(p)<=B and log(p)>=1.

For positive row dimension R, a certificate that charges h for every row dimension costs R*h*log(p). The selected cap is
    5*R*log(1+b^2)*B <=15*R*L*B.
Since L>=64 and L^41-1>15L, the uniform row-dimension construction exceeds that entire cap. This conclusion concerns this upper-bound construction. It is not a lower bound on the optimal index, the actual cost of any one row, or the possibility of the selected-index supplier.

The marked and unmarked collision formulas are different. The baseline actual full-mark theorem cancels its collision sum; the unmarked empty mark does not. The controls include a small two-place collision model to test that distinction, explicitly without claiming to reconstruct the actual marked-place arithmetic. The ramified constant has d^2=1 mod N0 and d is not -1 mod N0, which prevents -d^e=1 for every positive e; the controls check the exact period certificate and 32 displayed powers.

## 4. Executed finite controls and immutable evidence
The Python file write failed during the offline transition and no Python execution is claimed. The exact control algorithm was implemented and executed in the available V8 code isolate using BigInt rational arithmetic.

- JS source Git blob: d7ffd86fe75bb2b755a13e69ab696580e11fefc7.
- JSON receipt Git blob: fc47966b882507a37493678cc02f479fca500c7a.
- Execution: 2,424 checks, comprising 2,423 exact integer/rational checks and one explicitly marked floating-point negative check for the omitted log(p).
- 192 small rational matrix fixtures were each compared against independent exact determinantal-minor valuations.
- Every matrix certificate checks integral row-operation coefficients, the UYV identity, unimodularity, all original rows becoming integral, and the determinant exponent.
- Boundary cases cover the empty family, zero-dimensional carrier, repeated rows, integral and zero rows, ambient independent rows related modulo N, partial cancellation, nonidentity integral local-unit actions, a deliberately bad-prime action, and a deliberately uncleared companion row.
- A separate finite arithmetic control checks that the Fourier-level charge is counted once.

The matrix model is O=Z_(p), N=O^d. The good and bad local actions are finite synthetic analogues, not instances of the actual D.MFoldTwist. There were zero evaluated automorphic Data and zero compiler/kernel checks. The code can be run with Node and prints the deterministic JSON receipt.

## 5. Exact first unresolved mathematical supplier
Let
    S = (m48ExceptionalPlaces D).erase D.N,
    levelCharge = card(w.t)*dim(Column)*allowedLoss(N)*log(N),
    cap = 5*rowDim*log(1+b^2)*budget.

One still needs, uniformly for every actual P,D, one admissible w and one nonnegative price function on S with
    levelCharge + sum_(p in S) price(p) <= cap,
and, for every p in S, every p-adic place and every permitted MFoldTwist with p coprime to its levelNorm, an actual matrix A over embValRing such that
    exp(-price(p)) <= norm(iota_p(det A)),
    every row of Theta_theta(A*w.y) belongs to integralForms iota.
This is the actual outstanding source-specific determinant-price estimate. The local matrices may vary with the place and twist; the chosen w and the price bound must work for all of them.

An equivalent useful sufficient representation is to produce local generators of the image of the selected-family module modulo N, with individually proved clearances, and prove that the summed logarithmic pivot prices obey the displayed global bound. The new quotient-pivot lemma supplies the finite-algebra part only.

B051 and B052 do not furnish an already-independent resolution of this task. B051 records specialist/open joins for the actual column operator's HasType, marked-place application and raises estimate; B052 records corresponding depth-factorization, projector and elementary-divisor joins. Calling the old marked-index endpoint through the existing hybrid bridge would restore its credited dependency rather than prove strict independence. The transfer from a legitimate lower column bound to the selected rows must retain the actual seesaw, scaled inclusion, good projector and every permitted twist/place hypothesis.

ST29's primitive coefficients and two coprime evaluation grids do not prove that the actual projector has cheap image. ST30's dual/exterior readout and ST31's weight-block rank-capacity bounds retain an actual readout/rank premise. They provide no automatic uniform projected index cap. In particular a primitive coefficient population need not have an integral short sub-basis, and all-conjugate ordinary smallness does not control p-adic denominators.

## 6. Status and provenance
The three new Lean proof bodies are additive candidates with no admitted proof status. Their proofs use the existing generic ValuationPivotMatrix and Mathlib algebra; the claimed generic statements do not call any RH terminal or attributed arithmetic supplier. Exact compiled closure has not been measured. The physical-row instantiation still retains the supplied Alpöge / Claude / Anthropic ordinary and local gauge inputs as specified in the assignment; its provenance must remain explicit.

No strict supplier, exact RH terminal, aggregate supplier or S34P.09 net dependency saving was proved by this work. No global claim flag, frozen target or shared branch was changed by this subtask. Immutable blob uploads preserve only reviewable source and finite-control evidence.
