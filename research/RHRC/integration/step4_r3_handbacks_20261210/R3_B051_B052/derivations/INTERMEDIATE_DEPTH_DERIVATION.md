# R3-02 intermediate marked depth: mathematical handoff

Source baseline: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
Fixture ancestor: `ea204b96808dfdfcc02773f6d1891d589d86bc82`.
All statements below concern the actual B051/B052 and M48 source. The Lean
candidates require the separately recorded qualification results; this note
does not claim their compilation. No original frozen unit is owned or promoted.

## 1. New actual arithmetic filtration statement

Fix P,D,p, an original p-adic place iota, a full marked set Lambda, and the
existing rational q at the retained local exponent. Write

- O = `embValRing` for this place, a valuation subring of C;
- A = `Data.integralColumns`;
- Y = `(Lambda.attach.toList.map hLambda.1.markOperator).prod ^ D.m`;
- j = `D.jetCeil p = ceil(2 m f A_weight / p)`;
- W = the actual `D.ramifiedColumns`, with its literal inclusion i:W→Column;
- S_a = Y(A) + p^a A and K_a = i^{-1}(S_a);
- f_s = the O-linear restriction of `(q:C) • D.projectedPoincare s`.

For every natural a≤j,

    p^(j-a) S_a ⊆ S_j,
    p^(j-a) K_a ⊆ K_j.

Proof: write x=u+p^a v with u∈Y(A), v∈A. Then
p^(j-a)x = p^(j-a)u+p^jv. The first term remains in Y(A) by
O-submodule closure. No splitting, Smith coordinates, primitive factor, or
integral retraction is used. Restriction to W commutes with scalar
multiplication, so the same implication holds after the actual ramified comap.

The existing actual marked-integrality bridge gives, for every allowed
multifold twist theta,

    Theta_theta(p^(j-a) f_s(x)) is integral,  x∈K_a.

This is the new `Data.m48_marked_intermediate_physical` candidate. It is an
arithmetic **torsion-depth** estimate. In the actual physical quotient Q_theta,
the image of K_a lands in Q_theta[p^(j-a)]. It is not the statement that K_a
maps into N_theta+p^a M.

## 2. Quantitative determinant charge at every truncation

`Data.IsMarked.hasType_markOperator` supplies, at every a, the literal bound

    (128 A_l logB/(m p) + a/x^14 + x^40) dim_C(Column)

for the l-th marked operator. `HasType.prod` multiplies the operators in the
same ordered repeated list used by Y, adding their charges. Thus some natural
ell(a) satisfies the uniform arithmetic bound

    ell(a) ≤ C_Lambda(a),
    C_Lambda(a) = m Σ_(l∈Lambda)
      (128 A_l logB/(m p) + a/x^14 + x^40) dim_C(Column),

and `IndexDvd A S_a (p^ell(a))` holds. The candidate retains the raw list-sum
formula, exactly matching `HasType.prod`; no unproved normal-form conversion
is needed by its proof. For nonzero m the displayed expression simplifies to

    C_Lambda(a) = dim_C(Column) [
      128 (logB/p) Σ_l A_l + m |Lambda| x^40
        + (m |Lambda|/x^14) a ].

Both the natural ell(a) and the raw marked bound may depend on iota and Lambda:
the actual `markExponent` counts fibers of the place-dependent induced-place
map. For a fixed iota and Lambda the bound is uniform in families and twists.
An all-place majorant follows by the disjoint-fiber identity

    Σ_(l∈Lambda) A_l
      = A_weight * #{tau∈tops : inducedPlace(tau)∈Lambda}
      ≤ A_weight * |tops| ≤ A_weight * f,

and the existing `Data.IsMarked.card_le`, which states |Lambda|≤f. All
coefficients are nonnegative, so

    C_Lambda(a) ≤ Cbar_p(a)
      := [128 A_weight f logB/p + m f(a/x^14+x^40)] dim_C(Column).

This majorant is independent of the original place and chosen full mark. Its
displayed derivation is paper mathematics; no separate Lean majorant root is
claimed. Choosing a_p≤j_p before the place gives an all-place intermediate
charge |t| Cbar_p(a_p) log p, with residual clearing depth j_p-a_p. At
a=j the existing stronger simplified estimate is

    ell(j) ≤ 3 loss(p) dim_C(Column),

from `Data.IsMarked.hasType_prod_markOperator_pow`. That endpoint estimate is
existing source, not a new R3 claim.

Pull `IndexDvd` back through the ramified inclusion. For fixed iota, define the
common residual target

    N_r^all = intersection over theta with gcd(p,level(theta))=1
      of {y : Theta_theta(p^r y) is integral},  r=j-a.

This is an O-submodule. The new physical lemma says every f_s(K_a) lies in
N_r^all. Apply `IndexDvd.comap`, and then the existing finite-translate
`IndexDvd.sup`, to the actual maps f_s. This yields the new
`Data.m48_marked_intermediate_family_matrix` candidate:

    exists ell(a) ≤ C_Lambda(a),
      for every finite translate set t and every eligible finite row family y,
        exists B over O,
          det B divides p^(|t| ell(a)), and
          for every coprime multifold twist theta and every row i,
            Theta_theta(p^(j-a) Σ_k B_ik y_k) is integral.

The order is deliberate: ell is chosen before the family, and B is chosen
before theta. The rows may repeat, may be dependent, and may be empty. This
uses the original `IndexDvd` definition with square matrices on the complete
caller family. No field-independent/quotient-independent identification is
made. The same rational q is retained throughout.

This is a universal intermediate certificate for actual eligible families;
its cost still includes both |t| and dim_C(Column). It is not a claim that the
required universal affordable normalization has been proved.

## 3. Coordinate-free meaning and what may not be inferred

For M equal to the O-span of the finite family of actual translates, the
argument is an `IndexDvd` estimate for M modulo its common residual-depth
submodule. For each theta this supplies a bound for the quotient of Q_theta
by Q_theta[p^(j-a)]. This conclusion is independent of basis choices.

O is not asserted to be a DVR, and p is not a uniformizer. Neither O/pO nor
the physical p-power layers are automatically vector spaces. A source
determinant exponent does not by itself give a count of physical pivots
surviving a layer. In particular, no integer invariant-factor decomposition,
finite presentation, or ceiling-free equality between determinant valuation
and a sum of least integer clearing depths is claimed here.

The companion R3 quotient-image theorem supplies the true actual layer maps.
If the source image layer has an O-generating family of r_k elements, its
surjective image in the physical layer also has at most r_k generators. With
H=D.m48ProjectedClearance p and p^H Q_theta=0, generator bounds for every
physical layer p^kQ_theta/p^(k+1)Q_theta would yield a total determinant
exponent sum_(k<H) r_k: each adjacent quotient is annihilated by p, so its
rank-generator certificate has price p^r_k, and `IndexDvd.trans` composes the
adjacent certificates. This requires actual layer generators or a justified
valuation-module substitute. The new C_Lambda(a) estimates do not silently
supply those generator counts.

## 4. Why the tempting stronger source-image statement is still missing

To replace the torsion-depth comparison by the stronger truncated-image
comparison one would need a source-specific identity such as

    (Y(A)+p^a A) intersect W
      ⊆ ((Y(A)+p^j A) intersect W) + p^a(A intersect W),

or a sufficiently cheap substitute modulo the actual family-map kernel.
The relevant source defines `ramifiedColumns` as the range of
`ramifyingOp univ`, a product of operators `1-centralRep(centralGen w)`.
It is not supplied as an integral idempotent commuting with Y. Its range
description alone does not justify splitting the ramified intersection.
The intermediate theorem above bypasses this missing retraction honestly.

## 5. All-place selected and universal receiving obligations

For a selected prefix w, the ordinary family and q are fixed first. A local
charge E_p must be chosen without dependence on iota or theta, although local
matrices may depend on both. The precise receiving budget in
`m48_exact_short_of_served_places` is

    L_N + Σ_(p in exceptional\{N}) E_p log p
       ≤ 5 rowDim log(1+b^2) budget,

where

    L_N = |w.t| dim_C(Column) allowedLoss(N) log N,
    allowedLoss(N)=4 m f b.

One route is a uniform arithmetic bound on the actual physical layer
generator counts r_(p,k)(iota,theta) such that

    Σ_(k<H_p) r_(p,k)(iota,theta) ≤ E_p

for all original places and all coprime multifold twists. The onto maps in
the companion result identify a concrete source layer whose generators can
be tested for this purpose. This is stronger and more informative than
assuming one independently selected depth for each translate kernel.

For the universal receiver the same estimate must hold for every finite
eligible family at the same q, including dependent/repeated/empty families;
the charge can depend on the caller's permitted finite translate data but
not on the later place or twist. The strict target remains the original
S4.05/.06 contract. This lane does not change it or treat a selected prefix
as a universal proof.

The new intermediate matrices give another concrete sufficient route. Clear
the remaining residual depth r=j-a on quotient pivots of the transformed
family. The existing valuation elimination bounds their number by rowDim,
so the resulting exponent has the derived upper estimate

    |t| C_Lambda(a) + rowDim (j-a).

The exact matrix construction for this last rank reduction is not a new
candidate in this delivery; it follows by applying existing quotient-pivot
recombination to B y and composing matrices. The already available uniform
physical annihilator H can be used to replace j-a by min(j-a,H) when its
hybrid-scale hypothesis is satisfied. Neither estimate is asserted to fit
the required cap.

Moreover C_Lambda(a) is an affine upper envelope. For a fixed residual rank,
its combination with the linear residual price is affine on the active
interval. Optimizing that envelope over intermediate a alone cannot improve
on the better endpoint bound (full retained source cost versus uniform
physical rank clearing). A useful saving requires a sharper surviving
quotient estimate, nontrivial kernel removal, or a more informative layer
profile. The new theorem exposes the correct object for that estimate.

## 6. Served case d=9239, p=535919

The exact arithmetic fixture gives N0=18480, p+1=29 N0 and o0=1. The source
proves p prime, chi_K(p)=-1, p nonsplit/served, and failure of the unmarked
scale test. Thus at this p the existing hybrid q has exactly the retained
valuation required by the new intermediate theorems.

Put L=logB, B0=budget, R=rowDim, H=m48ProjectedClearance p, and assume R>0
before forming the ratios below. Existing source proves L≥64 and

    H > (L^41-1) B0,
    log(1+b^2) ≤ 3L.

If even the entire selected cap were assigned to this prime, an affordable
tested depth sum E would have to satisfy

    E log p ≤ 5 R log(1+b^2) B0,
    E/(R H) < 15L/((L^41-1) log p).

At L=64 the latter upper bound is approximately
`6.4356182160313138825e-73`; it decreases for L≥64. Here
log(535919)=13.19173830923026648..., and
64^41-1=113078212145816597093331040047546785012958969400039613319782796882727665663.
This is an exact-source necessary budget scale with a numerical evaluation
of its constant, not an observation of the physical layer profile.

For example, the fraction of pivots charged at the full H cannot exceed this
quantity if the proposed diagonal tested-depth certificate is affordable.
No assertion is made that the actual physical quotient has that many or that
few pivots. The actual matrices/data of an admissible D are not supplied as
a finite numeric instance; the finite diagnostic therefore does not report
an invented physical depth profile.

The smallest useful remaining arithmetic statement is a uniform bound on
the generating mass of the actual surviving layers (or an equivalent
determinant certificate after the exact family-map kernel is removed) at
this budget scale. The full ambient B051 type bound, even though arithmetic
and valid, retains source dimension and does not establish that statement.

## 7. B052 accounting and origins

`TwistingData.exists_depth_factorization` produces two end factors d,d'
whose determinants each divide w^S. Both occur in
`TwistingData.hasType_twisted_hecke`; their product is w^(2S)=p^S using w^2=p.
Discarding one end would halve the true paired depth contribution.

The middle pairing retains the approximate projector, excess condition and
the explicit `hY` intertwining. With A0=(k+k^2)(o0 N)N, its construction uses
c=2A0+2 and the `HeckeSizes` condition 6c+2≤y so the two excess thresholds
used by the projector and primitive ends are compatible. The final type
bound is (z+kappa*a+y)|X||I| at truncation a. This is transported to actual
columns by `Columns.hasType_markOperator`, whose hY is proved through the
integral free-level coordinate map. That hY is not the physical f_s map.

The new actual candidates invoke the retained B051/B052 type theorem and
the R2 actual marked-integrality bridge. All upstream attribution is kept.
They do not use `exists_indexDvd_Bmu_divisible`, `short_forms`, a terminal RH
theorem or a claimed physical-rank replacement. Full transitive closure and
origin checks remain separate qualification phases.

The result is an additional arithmetic filtration comparison and a concrete
all-twist intermediate matrix interface. Affordable selected/universal
normalization, strict independent supply, RH and C1 remain open.
