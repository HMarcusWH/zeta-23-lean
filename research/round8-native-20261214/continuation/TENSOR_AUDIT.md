# Native finite tensor continuation: verified scope and remaining suppliers

## Result

This continuation constructs a genuine commutative semiring of finite
based tensors at one fixed finite site type, modulo mutual restriction
by actual local matrices. It also proves the actual ordered polarized
matrix-window factorization and single-slot cancellation, arbitrary-order
scalar bit-polynomial congruences, and the all-exponent finite Dwork slope
calculation. These are supporting native results. T01, T24, T33 and the
complete RH proof remain OPEN.

All twelve new candidate modules were compiled with the authenticated
host Lean 4.33.0-rc2 and pinned Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`. The final quotient-semiring
module and its noncollapse facts compiled with exit 0. Independent
expected-statement consumers and combined source qualification are a
separate gate owned by the integration lane. Candidate compilation here
is not two clean dependency rebuilds, alternate-kernel replay, or manual
scientific admission.

## What became formally true

### Concrete arrays and their quotient

`BasedTensor R A` is the actual coefficient function on the product of
the basis alphabets. `restrict` sums the source coefficients multiplied
by one local matrix entry at every site. Identity and composition are
proved, including the full sum over every intermediate assignment.
The restriction relation is a preorder and is preserved by ordinary
coefficient addition, coefficient-ring homomorphisms, tensor products,
and the specified disjoint-block direct sum.

Alphabet pushforward sums coefficients over its actual fibers. It can
change label information and is explicitly different from changing
the coefficient ring. Basis equivalences are realized by local
permutation matrices. Tensor-product and direct-sum associativity,
commutativity, both distributive laws, and zero/unit laws are proved
through explicit alphabet equivalences.

`FiniteTensor` retains the alphabets, their finite instances, and the
coefficient array. `TensorClass` is exactly the quotient by mutual
local-matrix restriction. The `placed_tensor_semiring` instance is
constructed from the concrete operation congruences and laws. No
semiring instance or spectral law package is assumed. The exported
`tensorClass_zero`, `tensorClass_one`, `tensorClass_add`, and
`tensorClass_mul` identify the class operations with their concrete
representatives. `tensorClass_eq_iff` identifies quotient equality with
the actual mutual restriction relation.

The zero/noncollapse checks are mathematical theorems:

* `FiniteTensor.zero_res_iff` identifies restriction from zero with
  literal zero of the target coefficient array.
* `FiniteTensor.Res.to_zero` requires a nonempty site support and
  supplies actual matrices deleting the target coordinates.
* `tensorClass_eq_zero_iff` identifies quotient zero with literal
  coefficient zero, again on nonempty support.
* `tensorClass_zero_ne_one` proves that a nontrivial coefficient
  semiring gives distinct zero and unit classes.

Shared labels retain their alphabet under coefficient-ring change.
The literal diagonal array has coefficient 1 on constant assignments
and 0 on nonconstant assignments; the constant-assignment statement
keeps the necessary nonempty-support hypothesis.

### Ordered windows

The source-ported `Series` is a multiset-indexed polarized convolution
ring, including over noncommutative coefficient rings. Its multiplication
counts all slot splittings. Slot insertion satisfies the Leibniz rule.
The actual Newton iteration stabilizes every coefficient after the
proved degree bound and constructs inverse fast and slow factors.
The factors have the asserted signed-displacement slope support.

Native `WindowLaws` proves ordered interval refinement, exact support
in `[a,b)` for every nonzero positive-degree block, and vanishing when
one marked input letter has every nonzero block entirely below or above
its window. The assumptions require commuting input letters; they do
not assume that displacement cuts commute. The coefficient forms apply
to every multiset of the remaining slots and permit torsion rings.

### Arbitrary-order bit and Dwork algebra

`BitPolynomial` uses the unchanged literal upper binomial half from the
baseline `FiniteIdentities`. For every positive k and every commutative
ring it proves the complementary-polynomial identity, explicit factors
of order k at zero and one, the full idempotent expansion, and an
explicit factor `Y^k` at any idempotent. No enumeration of k or division
by factorials is used.

`DworkFinite` proves the exact all-exponent remainder sum and its
nonnegativity for real p at least 2. The resulting slope comparison
covers every exponent j at least 2 via j = n+2. Its Frobenius and paired
row identities are exact finite algebra over arbitrary commutative
rings.

## Provenance and trust boundary

The six original upstream source files and Apache-2.0 license were
retrieved at `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`.
Their exact original Git blob identities and SHA-256 values are recorded
in `UPSTREAM_WINDOWS.json`; the original bytes are retained under
`upstream-windows/`. Only the actual low-level Series, Definitions,
Newton, Slope and Cancellation proofs are ported. The standalone
matrix mask comes from API. No `Pot`, `WindowTest`, `Criterion`, price
law package, upstream endpoint, or foreign object is imported.

Port changes are namespace/import remapping, removal of upstream module
visibility syntax, omission of the unrelated correction-template API,
and two host-epoch `if_pos`/`if_neg` alias substitutions. The native
window consequences, concrete arrays, quotient, bit and finite Dwork
proofs are separate local derivations. The upstream toolchain and
Mathlib epoch are not adopted.

Observed axiom output for the quotient-semiring construction and
equality/representation roots contains only `propext`,
`Classical.choice`, and `Quot.sound`. The combined qualification must
check every selected root and the complete source-bound dependency
closure independently. No new axiom, proof placeholder, unsafe bypass,
or local heartbeat/trace policy change was introduced.

## First remaining T01 geometric supplier

The fixed-site quotient is genuine. Its connection to a varying finite
support of actual geometric placements is not yet proved.

Concretely, for every finite leg type I, finite alphabets A, placement
`p : I → V`, and finite nonempty supports D and E containing `range p`,
the next supplier must construct the grouped representative with
alphabet `∏ i : {i // p i = v}, A i` at v, construct the actual padding
maps to `D ∪ E`, and prove that the two padded representatives agree in
the quotient. The construction must also respect arbitrary local
linear contractions on the entire grouped space at a coincident point,
with compatibility under support enlargement, reindexing and trivial-leg
insertion/removal.

The existing `groupingEquiv` is an exact equivalence of assignments and
the existing `group` transports the actual coefficients. Neither is
being promoted to this missing varying-support/local-contraction
compatibility theorem. No spectrum instance is assumed to bypass it.

## Other remaining mathematical suppliers

* **T02–T19:** compact spectrum, strict/all-power comparison, scalar and
  closure comparison, ordinary and modular geometry, adelic comparison,
  and the actual common H/J functionals remain outside this closure.
* **T24:** Artin–Hasse integrality, local valuation estimates for the
  actual splitting function, certificate reductions, all admissible
  local price functionals, and the required zero-momentum exception
  remain unproved here. The finite slope calculation is not a tag
  pressure inequality.
* **T33:** the scalar bit congruences and actual operator-window
  construction have not yet been assembled into the complete printed
  bit/window identity with its coefficient and circuit bounds and its
  physical tag/shift model correspondence.

No full work package is marked complete by this supporting result.
RH, Step 4, and the independent closing inequalities remain OPEN.
