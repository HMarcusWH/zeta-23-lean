# ERH theorem interface — final audit

## Theorem 4.2 (PDF pp. 29–30)

There exists **one** geometric tensor functional H on placed tensors over the algebraic closure of Q. For every number field F contained therein, every λ>0, and every finite place v of F, there are local tensor functionals P over F at (v,λ) satisfying P(T)≤H(T)+λ log F_v(T) for **every** nonzero tensor over F (4.3). B_v(T) is the supremum over all such globally admissible P. For every nonzero T, 0≤Σ_finite n_v(B_v(T)−H(T))+λΣ_infinite n_v log F_v(T) (4.4); finite sum converges. H is fixed before F, λ, T; P witnesses may differ with them.

Proof imports ACH A.1(1)–(3) for totally imaginary E, restricts fields, selects witness values at least weighted averages, and uses product compactness over all field/tensor/functionals coordinates. Finite-intersection property uses one totally imaginary compositum. The common-H issue is explicitly addressed, not silently assumed.

## Lemma 4.3 (PDF pp. 30–31)

For each admissible P at v (Theorem 4.2), there is a geometric J on residue tensors with J(reduction T)≤P(T)≤H(T) for T integral at v (4.5). For nonzero T, normalize by maximal-norm entry c to get J(reduction T/c)≤P(T)−λ log|c|_v≤H(T). Define J by small-placement-dilation derivative lim_{a↓0}P(a·lift(U))/a. Strictly negative P_0 difference between lifts plus soft direct-sum bound proves lift independence. Fix P once at split place (α), retain resulting same J throughout; later changing comparison field or other P does not change this retained J≤H inequality for tensors over K.

## Definitions 3.2 and 5.3 (PDF pp. 20,33–36)

Regular data: finite Galois K/Q, degree d, h∈Gal(K/Q), fixed large rational q splitting completely with principal prime (α), δ∈(0,10^-3), a=1/2−δ, ξ=δ/1000, m=q^u≈X^a. Compact bands L°⊂L and H in [m^-ξ,m^ξ], polynomially bounded interval count, polynomial positive length/gaps, H has ≈logm components with logarithmic length/gaps ≍1. L is q^Z fundamental domain, |L|_log=logq, small trim loss ≤m^-3 with polynomial separation.
Admissible family uses centered label tensor T, n≥1 lanes, low signals x_i held on polytopes K_i containing O and copied mod α to V_i=v_iD>0, exact output labels y_j copied to D/100. Output log widths ≤m logq/d+o(logm) (5.2). The QP size conditions apply to the low-signal data K_i, S_i, v_i, s_i, h_i and per-lane low-signal count; they do not impose QP bounds on every ordinary tensor leg. The bands S_i are q^Z fundamental domains. Angular budget (5.3) ≤n m^(2+50ξ). Universal tag test ranges over every unramified p≥X/m^(5ξ), place with arithmetic Frobenius h^-1, l∈L°, and every virtual spectral algebra satisfying initial held-value tag m and low-signal h(x_i) tag 1 conditions. Then every h(y) must pass tag m at every compactified momentum with horizontal coordinate 1 (5.5). Only original T held values allowed in test.

## Theorem 5.5 (PDF p. 36; proof Part III)

For regular data satisfying prime excess (3.4), **every** H as 4.2, **every** associated J at (α) as 4.3, and **every admissible family** obey J(T+)≤H(T)+B_low+o(n), equivalently e(T)≤o(1).

## Theorem 5.6 (PDF pp. 36–37; proof Section 14, construction Parts V–VI)

For regular data with sufficiently large fixed q, **every** H as 4.2 and **every** associated J as 4.3 admit **some admissible family** with e(T)≥(Δlogq/100)A−o(A), A=floor(sqrt(logm)), Δ=(1/2)∫_2^3dt/(1+t²)^(3/2)>0. q threshold can be chosen before bands; X threshold may depend on family regularity constants. No prime-excess inequality required.

These quantifiers yield a contradiction only if the same regular data, H, J, and construction family satisfy all interfaces. The native proof of RH invokes Lemma 3.3; a replacement bridge must independently supply its full regular-band conclusion, not merely a pointwise excess.

## External dependency caveat

The three attachments are not self-contained: ERH additionally imports [Geom], Euclidean geometry in the asymptotic spectrum of tensors (November 24, 2026), including algebraic-closure extension and Zariski-closure monotonicity (Lemmas 2.1–2.3), plane extension/reflection (Prop 3.3/Cor 3.4/Thm 4.3), and copy costs. Revealing a finite label, Lem 6.1 pp. 38–39, explicitly requires closure results. ATG Theorem A.1 is cited for abelian-code Gaussian-cut formula (p. 37); that interface was separately checked by the ATG auditor. The retrieved Geom source and its focused extension/curvature audit are recorded in round8/geom/DEPENDENCY_AUDIT.md. No concrete defect was found in the focused chain; the later general flat-existence modules were not independently certified.
