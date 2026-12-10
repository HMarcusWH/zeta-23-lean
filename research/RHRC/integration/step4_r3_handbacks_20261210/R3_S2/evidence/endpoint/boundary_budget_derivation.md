# R3 S2: actual signed boundary budget

Status: paper derivation; no claim of Lean qualification or independent arithmetic supply.

## New receiving condition

Fix one allowed prime d. Retain the explicit `SevenEighthsNonvanishing` premise and all provenance of the existing centered character formula. Put theta=7/8 and

A_d = sum_{rho in C, 0<Re rho<1, Re rho=theta} |weightedResidue(d,rho)|.

This is the sum of norms AFTER the actual signed occurrences have been grouped at exactly equal complex locations. It differs from the sum of individual occurrence norms. The latter is an upper bound but may discard large exact cancellations.

The new sufficient arithmetic input is A_d<1. Then eventually

primeError(d,18480,x) <= x^(-1/8).

The selected prime is fixed before the cutoff. For the selected endpoint supplier, d must additionally meet the original finite-height TwistsAvoid condition. No such d or bound A_d<1 is supplied here. This only treats beta=7/8, not the full S2.04 interval.

## Proof

Write a_j=primeErrorZeroWeight(d,j)/(rho_j(rho_j-1)). The existing theorem says sum_j |a_j| is finite. At each site rho the actual exact sum of all finite character/multiplicity contributions is weightedResidue(d,rho). Thus

sum_rho |weightedResidue(d,rho)| <= sum_j |a_j| < infinity.

This follows from the finite triangle inequality and nonnegative Fubini, and supplies absolute convergence rather than inserting it as an assumption.

For x>=1 the original centered formula can therefore be regrouped by complex location:

R_d(x) = V_d(x) + sum_rho r_d(rho) x^(rho-1),

with |V_d(x)| <= C_d x^(1/16-1). The coefficient identity has the correct sign: untwisted occurrences have negative weights with denominator rho(rho-1), which gives the same positive untwisted contribution with denominator rho(1-rho).

The explicit hNV premise ensures r_d(rho)=0 at sites with Re rho>7/8. Split the remaining series into Re rho<theta and Re rho=theta. The existing R2 strict-location result, applied to the GROUPED coefficients, says that for every epsilon>0 the lower integral plus the norm of the strict-left sum is eventually at most epsilon x^(theta-1). This does not require a uniform gap from the boundary.

Every boundary power has modulus x^(theta-1), so the boundary sum has norm at most A_d x^(theta-1). Choose epsilon=1-A_d>0 and use the triangle inequality. This proves an eventual absolute bound with coefficient one, and hence the requested one-sided upper. The same derivation with epsilon=(1-A_d)/2 gives the stronger eventual absolute coefficient (1+A_d)/2<1. That coefficient belongs to this one fixed prime and is not a rich-population or fixed-prime energy supplier by itself.

Cancellation at every boundary site implies A_d=0, so the new condition follows from the prior cancellation condition. Conversely, the receiving condition allows nonzero boundary residues whose total norm is below one. This is a genuine weaker sufficient condition for the endpoint receiver; it is not an assertion that any actual nonzero boundary residue exists.

## Exact remaining arithmetic task

For each finite T>=0, construct one allowed d with TwistsAvoid(d,7/8,T) and prove the all-height actual signed mass A_d<1. A finite list of residues is insufficient unless the omitted tail has a certified bound keeping the TOTAL below one. In particular it is invalid to choose different d for the finite part and the tail, or to change d when increasing a height cutoff.

The normalized quantization r=(U-V)/(3840 rho(1-rho)) turns this into

sum_{Re rho=7/8} |U(rho)-V_d(rho)| / (3840 |rho(1-rho)|) < 1.

At the real site 7/8 a unit order imbalance contributes 1/420. Nonzero residues at large height can be small because their denominator grows quadratically. Unlike the below-one normalized pointwise quantization criterion, this UNNORMALIZED total mass does not force every integer imbalance to vanish.

## Secondary paper-level endpoint constraints

With t=log x, the same grouped formula gives

e^(t/8) R_d(e^t) = B_d(t) + o(1),
B_d(t)=sum_tau r_d(7/8+i tau) exp(i tau t),

where the series is uniformly absolutely convergent. Strict-left decay follows from the existing R2 dominated-convergence argument. Frequency coefficients refer to exactly coincident sites, so no artificial multiplicity cancellation is assumed.

A Cesaro average against exp(-i tau t) extracts r_d(7/8+i tau): the average of exp(i omega t) tends to zero for omega !=0 and to one at omega=0; absolute summability controls the tail uniformly. Hence an actual absolute little-o estimate at exponent -1/8 forces every boundary coefficient to vanish. Together with the R2 sufficiency, boundary cancellation is equivalent to that stronger little-o conclusion under hNV and the centered formula.

A one-sided coefficient-one upper only gives positivity constraints. Let c(t)=1-B_d(t). For any finite distinct real frequencies lambda_i and complex coefficients z_i, the limiting average of (1-e^(t/8)R_d(e^t))*|sum_i z_i exp(i lambda_i t)|^2 is nonnegative, because the first factor is eventually nonnegative. Expanding the uniformly convergent series yields the positive-semidefinite matrix

H_ij = delta_ij - r_d(7/8+i(lambda_i-lambda_j)).

In particular b0=r_d(7/8) is real, b0<=1, and |r_d(7/8+i tau)|<=1-b0 for tau!=0. At tau=0, b0=(U(7/8)-V_d(7/8))/420, so the one-sided upper forces U(7/8)-V_d(7/8)<=420. The sign matters: this is an upper restriction, not an absolute bound on that integer difference. When the selected prime additionally satisfies TwistsAvoid(d,7/8,T) with T>=0, its definition has NON-STRICT real threshold 7/8<=Re(s); therefore all twisted orders at the real site 7/8 vanish. The necessary inequality then specializes to U(7/8)<=420. Without this avoidance premise, retain the signed difference U-V_d. These are paper deductions, not new Lean-qualified roots.

The weaker necessary bound sup_t B_d(t)<=1 follows using recurrence of finite trigonometric sums and uniform absolute convergence; strict sup<1 is sufficient. The equality case requires the actual vanishing remainder's sign near maxima, so sup<=1 alone must NOT be advertised as sufficient. A synthetic function with B=1 and a positive vanishing remainder demonstrates that distinction; it is not an actual L-function counterexample.

## Selected-endpoint family eliminates the prime from finite matrices

Suppose that, for every T>=0, the original endpoint choice at beta=7/8 gives an allowed d satisfying both TwistsAvoid(d,7/8,T) and its eventual coefficient-one upper; retain hNV. Fix distinct finite frequencies lambda_i and choose T>=max_ij |lambda_i-lambda_j| BEFORE d. Because the avoidance predicate includes Re(s)=7/8, all twisted orders vanish at every matrix-entry site rho_ij=7/8+i(lambda_i-lambda_j). The preceding positive-semidefinite matrix therefore specializes to

H_ij=delta_ij - U(rho_ij)/(3840 rho_ij(1-rho_ij)).

This matrix is independent of d. Every finite such matrix must be PSD, regardless of which d the endpoint supplier chooses for that height. This step DOES NOT require a single d to survive all T, because d has been removed from the finite constraint by exact avoidance. It also DOES NOT prove a same-prime all-height cancellation theorem.

Consequences include U(7/8)<=420 and, for every nonzero tau,

U(7/8+i tau)/(3840 |(7/8+i tau)(1/8-i tau)|) <= 1-U(7/8)/420.

These are quantitative necessary conditions on the actual untwisted fixed-modulus boundary orders, not a proof of their vanishing. No off-critical zero is asserted. They are new paper-level deductions from the exact selected endpoint and the retained formula; Lean implementation remains unperformed.

## Full proof of the necessary finite-matrix restriction

Assume explicitly:

1. `SevenEighthsNonvanishing`.
2. The exact selected endpoint statement: for every real T>=0 there exists one d with AllowedPrime d, TwistsAvoid d (7/8) T, and eventually R_d(x)<=x^(-1/8).
3. Only the already existing actual centered formula and absolute occurrence summability are used to analyze that fixed d. Their formal qualification is not asserted here.

Set theta=7/8. First fix an arbitrary such d, not yet using avoidance. Let the actual grouped coefficients be b_d(tau)=r_d(theta+i tau). The grouped absolute summability proved in the candidate gives sum_tau |b_d(tau)|<infinity; the sum is understood over its at most countable nonzero support. Hence

B_d(t)=sum_tau b_d(tau)e^(i tau t)

converges uniformly on the whole real axis, defines a continuous bounded function, and may be integrated termwise over a finite interval. The actual formula and strict-left estimate give

F_d(t):=e^(t/8)R_d(e^t)=B_d(t)+epsilon_d(t),    epsilon_d(t)->0 as t->infinity.

The error is complex-valued in this identity, while F_d is real-valued. Its local integrability follows either from the formula, uniform convergence and contour regularity, or directly from the actual continuity of weightedRamp on compact positive x-intervals; multiplication by exp factors preserves continuity. No uniformity in d is claimed or needed.

For any real omega, put M_L(h)=(1/L) integral_0^L h(t) dt for L>0. Direct integration yields M_L(e^(i omega t))->0 for omega!=0 and ->1 for omega=0. For nonzero omega the exact value is (e^(i omega L)-1)/(i omega L), bounded in norm by 2/(|omega|L).

For any tau, absolute summability permits extraction of a finite partial sum whose omitted coefficient norm is less than any prescribed eta. Every omitted exponential has modulus one, so its contribution to EVERY Cesaro average has norm at most eta. Apply the preceding elementary limit to the finite sum and then let eta decrease to zero. This proves

M_L(B_d(t)e^(-i tau t))->b_d(tau).

A function tending to zero has Cesaro average tending to zero, provided it is locally integrable: split at a fixed late cutoff, divide the bounded initial integral by L, and bound the tail by its eventual supremum. The same works after multiplication by a bounded exponential or a fixed trigonometric polynomial. Thus

M_L(F_d(t)e^(-i tau t))->b_d(tau).

Since F_d is real, conjugating the averages proves b_d(-tau)=conj(b_d(tau)), including b_d(0) real. This supplies Hermitian symmetry from the ACTUAL real source, without assuming a separately formalized character-conjugation identity.

Now fix n distinct real frequencies lambda_1,...,lambda_n and arbitrary z_1,...,z_n in C. Put P(t)=sum_i z_i e^(i lambda_i t). The actual selected pointwise upper gives F_d(t)<=1 eventually. Consequently

Q_L=M_L((1-F_d(t))|P(t)|^2)

has nonnegative limit whenever that limit exists. Indeed its integrand is nonnegative beyond the fixed cutoff, while the initial compact integral divided by L tends to zero. The polynomial is bounded, so the epsilon_d contribution tends to zero. Expanding |P|^2 and using coefficient extraction gives

lim Q_L = sum_{i,j} conj(z_i)z_j [delta_ij-b_d(lambda_i-lambda_j)].

Thus the Hermitian matrix H^d_ij=delta_ij-b_d(lambda_i-lambda_j) is positive semidefinite.

Finally start with the frequencies, choose T=max_{i,j}|lambda_i-lambda_j| (T=0 for the empty case), and invoke assumption 2 to choose d. For every matrix-entry site rho_ij=theta+i(lambda_i-lambda_j), the exact TwistsAvoid predicate applies because theta<=Re(rho_ij) and |Im(rho_ij)|<=T. Every twisted entire-L value is nonzero, and hence its analytic order is zero by the actual order/nonvanishing equivalence already used by WeightedPoleData. Therefore

b_d(lambda_i-lambda_j)=U(rho_ij)/(3840 rho_ij(1-rho_ij)).

Substituting gives the d-independent positive-semidefinite matrix stated above. For each FINITE matrix the prime and cutoff are fixed throughout the proof. Different matrices may invoke different primes; there is no illicit all-height diagonal choice.

For n=1, positivity gives 1-U(theta)/420>=0, hence U(theta)<=420. For n=2 with frequencies 0 and tau!=0, both diagonal entries equal a=1-U(theta)/420, and the off-diagonal entries are minus a conjugate pair. The two-by-two positive-semidefinite condition gives |U(theta+i tau)/(3840(theta+i tau)(1-theta-i tau))|<=a. Because U is nonnegative, this is the advertised per-site inequality.

These deductions reduce endpoint supply to concrete all-height restrictions on the fixed-modulus boundary spectrum. They do not prove the restrictions, do not force all orders to be zero, and do not close S2.04. The finite matrices are necessary conditions only. The new Lean candidate formalizes the separate sufficient signed-mass receiver, not this Fourier/Cesaro argument.
