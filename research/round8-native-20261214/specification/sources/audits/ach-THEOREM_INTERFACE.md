# Exact ACH → ERH theorem interface

## 1. Conventions fixed before any theorem

ACH A1, PDF pp. 5–6, fixes a totally imaginary number field K, with normalized local weights

\[
n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q].
\]

The coefficient norm F_v is Euclidean at an infinite place and the maximum entry norm at a finite place. There is one embedding per infinite place. All logarithms are natural unless specified. The direct-sum width is

\[
W(S)=\sqrt{2\pi}\,\mathbb E\max_{x\in S}\langle x,g\rangle,
\]

where g is standard Gaussian in the plane. In polar coordinates this is

\[
W(S)=\frac12\int_0^{2\pi}h_S(\cos\theta,\sin\theta)\,d\theta.
\]

Thus a segment has its length, and the normalization is the same one used by ERH. Translation of S adds a centered linear Gaussian term and leaves W unchanged. A shared q-valued label at the points S has value W(S) log q for H and at finite places; at infinity its local value is (W(S)+λ/2) log q. These normalizations were visually checked on ACH p. 6 and ERH p. 29.

## 2. Theorem A.1 — what is actually quantified

**Source:** ACH p. 6; proof A2–A9, pp. 7–26.

For a fixed totally imaginary K:

1. There exists **one** geometric tensor functional H on all placed tensors over K.
2. For **every** λ>0, at every place v there exists a translation-invariant Borel probability distribution on local functionals P_v over K_v.
3. Every functional in the support satisfies the individual rules and the upper bound below for **every** tensor. The product inequality is an inequality of expectations.

For every nonzero T over K,

\[
P_v(T)\le H(T)+\lambda\log F_v(T),\qquad
\sum_vn_v(\mathbb E P_v(T)-H(T))\ge0.
\]

The sum converges; outside finitely many places its terms are nonpositive. H is fixed before λ and T. H is invariant under nonzero scalar multiplication, homogeneous of degree one under positive dilation of placement, additive under tensor product, monotone under tensor restrictions, and satisfies the soft direct-sum rule with width W(S). P_v is additive, has scalar value λ log|c|_v, is monotone under norm-at-most-one maps at a single point, and satisfies direct-sum width W(S)+λ/2 at infinity and W(S) at finite places. Both obey the leg movement bound distance × log dimension. The exponential of P_v is coefficient-continuous; P_v is plurisubharmonic at infinity. P_v need not be homogeneous under placement dilation.

Clause (4) is stronger than an upper bound on one input: if a K-linear operation L has uniform H-increase at most a, allowing arbitrary untouched extra legs, then it has uniform P_v-increase at most a+λ log||L||_v.

**Not asserted:** a deterministic selection of one P_v at each place that realizes the product lower bound simultaneously for every tensor. A.1 supplies simultaneous probability distributions, not simultaneous pointwise maximizing witnesses.

### Why the distributions can be chosen simultaneously

ACH p. 24 imposes finite partial-sum inequalities for finitely many tensors on a compact product of spaces of probability measures. A nonnegative weighted sum of constraints is represented by a tensor product with multiplicities. Additivity and the previously proved maximization/product inequalities provide the required separating inequality. Rational weights follow by scaling and real nonnegative weights by continuity. Compact convex separation then gives a measure satisfying every finite set of constraints, and compactness supplies all constraints. This is the correct convex form of simultaneous selection; it does not exchange expectation with a universal existential witness.

## 3. ERH Theorem 4.2 — one H for all number fields

**Source:** ERH pp. 29–30, equations (4.3)–(4.4).

There exists a geometric tensor functional H on placed tensors over \(\overline{\mathbb Q}\), chosen once before the number field, λ, and tensor. For every number field F⊂\(\overline{\mathbb Q}\), λ>0 and finite place v there are admissible functionals P with

\[
P(T)\le H(T)+\lambda\log F_v(T)\quad\text{for every nonzero T over F}.
\]

For fixed F and λ let B_v(T) be the supremum of P(T) over **all** such admissible functionals. Then

\[
0\le\sum_{v\text{ finite}}n_v(B_v(T)-H(T))
 +\lambda\sum_{v\mid\infty}n_v\log F_v(T).
\]

The finite-place sum converges. To obtain a finite-place saving, a later estimate must bound every admissible local P, or equivalently their supremum. Choosing one convenient P is insufficient for that use. ERH explicitly states that a different P may approach the supremum for different T.

### Totally imaginary K versus F=Q

This is not a missing hypothesis in the printed ERH interface. For a finite collection of requirements over fields F_i, take their compositum with Q(i), obtaining a totally imaginary E. Apply ACH A.1 over E. Restrict its finite local functionals to each F_i. At w|v, coefficient norms of tensors over F_i agree, integral local maps remain integral, and

\[
\sum_{w\mid v}n_w=n_v.
\]

For each tensor/place constraint choose a restricted local functional with value at least the weighted mean over places above v and the relevant distributions. This witness satisfies the upper bound on every tensor over F_i, even though its selection depends on the particular lower-bound constraint. Omitted integral places have nonpositive contributions.

All H/P coordinate values lie in compact intervals by moving their legs to the origin and using the movement bound. All functional rules and finite lower-bound constraints are closed. Every finite list is witnessed over one such E. Product compactness therefore supplies one global H and all the required (constraint-dependent) witnesses. Replacing the witnesses by B_v only increases the right-hand side. Enlarging the finite place set gives the stated convergence. This construction supports F=Q and all later finite extensions without changing H.

## 4. ERH Lemma 4.3 — the residue functional

**Source:** ERH pp. 30–31, equation (4.5).

For **each** admissible P at a finite place v there is a geometric functional J over the residue field with

\[
J(\bar T)\le P(T)\le H(T)\qquad(T\text{ integral at }v).
\]

More generally, divide a nonzero T by an entry c of maximal absolute value:

\[
J(\overline{T/c})\le P(T)-\lambda\log|c|_v\le H(T).
\]

For an integral lift T of a nonzero residue tensor U, the proof defines

\[
J(U)=\lim_{a\downarrow0}\frac{P_a(T)}a,
\]

where P_a is the value after placement dilation by a. At coincident points P_0(T)=0. Convexity and the movement bound make the limit finite. Distinct lifts have P_0(T−T′)=−b<0. The direct-sum estimate gives

\[
|P_a(T)-P_a(T')|
\le aW\log(1+e^{-b/(2aW)})=o(a),
\]

or exact equality when W=0, proving lift independence. Product, direct sum, local integral maps and homogeneity pass to the limit. Joint convexity needed here is proved in ERH Lemma 4.4, pp. 31–32, using exterior multiplication/contraction with entries 0,1,−1.

Immediately after the proof ERH fixes one P at the split prime (α), and its resulting J over F_q. Later uses of the adelic inequality may use different local P or larger number fields while retaining this **same H and J** and their reduction comparison for integral tensors over the original K. ERH p. 33 repeats this choice before introducing the scale-dependent tensor family.

### Consequence for changing tensors and weights

The same H works for every algebraic placed tensor. A scale-dependent sequence of tensors, signals, lanes or placements does not by itself violate these quantifiers. The selected J also remains fixed. This does **not** remove ERH's separate admissibility, height, angular-budget, regular-band or uniformity assumptions. Those hypotheses must still hold for the family used in its upper and lower bounds. No functional selection argument changes a prime band after the fact.

## 5. ACH Theorem H.1 — a separate, stronger interface

**Source:** ACH H1a–H1c, pp. 180–182; proof H2–H10, pp. 183–215.

H.1 is arithmetic transport for fixed finite polarized integral weight-zero variations of Hodge structure over fixed spread hyperbolic punctured lines. Its inputs include arithmetic level systems, suitable monodromy-spanning Hodge vectors and covectors, compact chart/path data, controlled arcs and coefficient heights, common digit bands, inertia-compatible bounded lists of tests, and two packets of embeddings of probability at least δ. It requires

\[
1+\log k+h_b+A=o(\delta S),\qquad k^{0.7}\le S\le Ck.
\]

The number field and tests may vary with k. For **each k**, one may choose an embedding from each packet, thermal data, a grid and a phase such that assertions (1) and (2) hold simultaneously for the entire bounded test list, with limits along the prescribed ultrafilter. Assertion (1) equates the limiting squared displacements. Assertion (2) bounds the common limit below by twice normalized conditional entropy. Assertion (3), the block size and anchor distance assertion, is universal over every embedding and admissible thermal/grid/band/phase choice.

This is not the assertion that one embedding works for every k, nor an ordinary convergence theorem, nor separate choices for separate tests. In H10, pp. 212–214, a common joint law of success indicators is taken over all dyadic replica counts. A point in its full-measure support with infinitely many successes is chosen; diagonalization also imposes the probability-one template conditions. The fields are constructed only after selection; the surviving range of parameters then permits a sufficiently small calibration parameter and a sufficiently large successful replica count. The table on p. 213 makes this order explicit. No independence of the success events is required.

The A.1→ERH 4.2 route does **not** invoke H.1, so H.1's additional assumptions must not be silently imported as extra obligations for that route or silently treated as automatically verified for an unrelated tensor family.

## 6. Common-band and dependency cautions

ACH E8, pp. 128–130, distinguishes exhaustion of the full band from restrictions to a prescribed finite band. Integral unimodular maps commute with the finite-band construction in the stated way. Dyadic rational changes of basis require denominator margins (E.14, Smith normal form). G10, pp. 177–179, also keeps explicit margins for moving scales and nonintegral changes of basis. Therefore a proof cannot switch between full-band and fixed-band conclusions without the corresponding locality bounds.

The pinned Bridge's prime-band construction is a different object: it states a single randomized band that works for a predetermined polynomial-sized list containing every possible endpoint transition, hence for all scales s in the permitted set. Its construction and exact bounds belong to the Bridge/ERH audit, not to A.1 or H.1. I read it completely but do not claim independent verification of every arithmetic endpoint estimate here.

ACH A.1 relies on the cited ATG modular tensor comparison and code-cut results, and on the external geometric tensor theory cited as Geom/[32]. Reading all three attachments does not itself reprove that external dependency. The selected formal comparator or formal endpoint does not, by itself, certify the full generality of ACH's tensor theorem.
