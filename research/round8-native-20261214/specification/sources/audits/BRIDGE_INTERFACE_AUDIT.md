# Independent ERH ↔ pinned Bridge interface check

## Scope and verdict

The full pinned `round8/corpus/Bridge_pinned.md` was read, followed by an independent check against ERH Definition 3.2 (PDF p. 20), Definition 5.3 (pp. 33–36), Theorem 4.2 (pp. 29–30), Lemma 4.3 (pp. 30–31), and Theorems 5.5/5.6 (p. 36). The prior audit was used for history, not as a substitute for these checks.

**No theorem-interface or quantifier mismatch was found.** This qualifies the conditional paper deduction under the imported tensor theorems. It does not certify their complete external dependency chain, transfer the printed parameters to Lean, or establish a native spectral proof of the upper bound.

## Rational specialization

Take K=Q, d=1, h=id, α=q. Every rational prime is unramified, the Frobenius condition is vacuous, the sole normalized local degree is 1, and (q) is principal and completely split. Thus ERH(3.4) becomes exactly Bridge(8):

\[
 \sum_{p:\ sp/X\in L^\circ}\frac{p-1}{p^2}\log p
 \ge \log q+m^{-1+\kappa}\qquad(s\in\mathcal H).
\]

The bridge uses the same δ range, a=1/2−δ and κ=δ/1000=ξ. Its m=q^u and X=m^(1/a) give exact m=X^a. These scales are explicitly allowed by the paragraph after ERH Lemma 3.3; Definition 3.2 itself requires only comparability. There is no mismatch between the bridge's prime weight and the p-adic saving d_p used in ERH 9–12.

## Regularity of both bands

Fix q and one failed R before taking u→∞. The bridge's H lies in [1,m^κ]⊂[m^-κ,m^κ], has Θ_R(logm) closed components, and logarithmic lengths/gaps between 1/R and R. Ordinary lengths and gaps are bounded below by a positive R-dependent constant and hence eventually by m^-26. Its component count is eventually below m^26.

For L, the phase mesh has O_q(m³) cells of lengths comparable to m^-3 on [1,q]. A cell's selected lift is multiplied by q^l with q^|l|≪_q sqrt(logX), hence all selected cells lie in [m^-κ,m^κ] eventually. Distinct phase cells have disjoint orbit interiors, so the selected intervals form one q^Z fundamental domain with logarithmic measure logq. Touching intervals may be merged for the component count. Any positive gap between selected intervals contains an omitted cell of the periodically extended phase mesh; inside the stated band that cell has length ≫_q m^-3-κ. Thus untrimmed positive gaps obey the required polynomial lower bound.

Trimming **each selected cell**, even where untrimmed cells touch, by m^-25 leaves positive intervals, makes internal trimmed gaps at least 2m^-25, and gives dist(L° , R\L)≥m^-25≥m^-26. Lost logarithmic measure is O_q(m^(3+κ−25))≤m^-3. Counts remain below m^26 eventually. This is precisely the regularity required in ERH 3.2, with uniform exponent 26; constants may depend on fixed q,R.

## Rounding and the common-dilation requirement

For each fixed s, distinct primes in [Y,Z] fall in distinct phase cells. If p>p' shared one, then for an integer k≥0,

\[
0<|p-q^kp'|\ll_q Zm^{-3}<1,
\]

an impossibility. The strict lower bound uses distinct primes above q, not merely distinct integers.

The endpoint separation argument needs both rational height and smoothness. Every possible untrimmed endpoint has denominator≤m⁶ eventually, and all prime factors of its reduced numerator and denominator are below Y. For distinct p,p'≥Y, p'E−pE' is nonzero by its p-adic valuation, so its absolute value is≥m^-12. If both corresponding scaled primes were within m^-25 of endpoints, the same absolute value would be≤2Zm^-25<m^-12. Thus at most one prime is an endpoint exception. This check also covers coincident endpoints and zero-probability lifts.

The draw for a cell is independent of every other cell. At a fixed dilation the prime contributions are therefore independent apart from the one bounded endpoint omission in the expectation estimate. Hoeffding gives exp(−cX^(2δ)/log²X), because η²Y=X^(2δ). The list of **all possible trimmed endpoints**, formed before the draws, has polynomial size; multiplying by the possible primes remains polynomial. Testing every breakpoint and one point in every complementary interval inside H is sufficient because all outcomes' sums are constant between those breakpoints. This produces a single L° for the entire H, allowing the dilation to be chosen later in ERH 12.2.2.

The principal errors are o(η): Y^-1/2/η=X^-δ, the logarithmic factors do not affect that strict exponent, and m^-3 log²X plus logX/Y are also smaller. The initial (2−o(1))η surplus leaves the η required in (3.4).

## Order of quantifiers

1. Fix δ; choose a sufficiently large **fixed** q for ERH 5.6.
2. If the bridge's cofinal upper fails, choose the fixed R witnessing failure. There is u0 such that M_R>8η for every u≥u0.
3. At each such level the strict supremum supplies one H with M(H)>8η; no maximizing band is required. Separation and rounding supply L,L° for that level with fixed regularity constants.
4. Fix one H-functional from 4.2 and one associated J from 4.3 at q. These functionals do not vary with the level, the band, the tensor, or the finite-place extension used in the arithmetic proof.
5. ERH 5.6 constructs one admissible family for these same data and functionals. ERH 5.5 applies to **every** admissible family for these data, so it applies to that constructed family.

ERH 5.6 explicitly places the threshold for q before the bands and permits the threshold for X to depend on their regularity constants (pp. 36–37). Thus choosing R after q is allowed. No uniformity over all R is needed.

## Contradiction and limitation

Both bounds refer to the same excess e(T)=(J(T+)−H(T)−B_low)/n. The lower coefficient is exactly

\[
\frac{\Delta\log q}{100}
=\frac{\log q}{200}\int_2^3\frac{dt}{(1+t^2)^{3/2}}>0.
\]

The common family would obey this positive coefficient times floor(sqrt(logm)), less o(sqrt(logm)), and simultaneously e(T)≤o(1). That is impossible. The bridge therefore yields its upper estimate under the four printed inputs. It does not become an independent native proof merely because its prime-excess step replaces ERH Lemma 3.3. The imported arithmetic tensor upper remains the source of the decisive arithmetic inequality.

The prior and current checks do not establish equivalence to the upstream Lean endpoint, whose B,J,m,X conventions differ. A compiled adapter or a direct independent formal import is a separate deliverable.
