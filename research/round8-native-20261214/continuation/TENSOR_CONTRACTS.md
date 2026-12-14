# Universal finite tensor continuation contracts

Frozen before implementation, 14 December 2026. Host source: PR #341 at
`96555f1f47974e1844dbc74b44d289c1f386f297`. Lean 4.33.0-rc2 and Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129` remain fixed. These supporting
declarations do not discharge the complete T01, T24 or T33 work packages.

## Arbitrary-order bit polynomial (T33 algebraic predecessor)

The definition is the existing literal upper binomial half

`bitPolynomial k x = ∑ u ∈ range (2*k), if k ≤ u then
  choose (2*k-1) u * x^u * (1-x)^(2*k-1-u) else 0`.

For every commutative ring R, define the explicit finite factor

`bitFactor k x = ∑ u ∈ range (2*k), if k ≤ u then
  choose (2*k-1) u * x^(u-k) * (1-x)^(2*k-1-u) else 0`.

Required universal roots, with no division, characteristic restriction, or
finite enumeration of k:

* `bitPolynomial_zero_factor (k : ℕ) (x : R) :
  bitPolynomial k x = x^k * bitFactor k x`.
* `bitPolynomial_complement (k : ℕ) (hk : 0 < k) (x : R) :
  bitPolynomial k x + bitPolynomial k (1-x) = 1`.
* `bitPolynomial_one_factor (k : ℕ) (hk : 0 < k) (x : R) :
  bitPolynomial k x - 1 = -(1-x)^k * bitFactor k (1-x)`.
* `bitPolynomial_idempotent_expansion (k : ℕ) (hk : 0 < k)
  (M Y : R) (hM : M^2 = M) :
  bitPolynomial k (M+Y) =
    M + (1-M)*bitPolynomial k Y - M*bitPolynomial k (-Y)`.
* `bitPolynomial_idempotent_flatness (k : ℕ) (hk : 0 < k)
  (M Y : R) (hM : M^2 = M) :
  bitPolynomial k (M+Y)-M =
    Y^k * ((1-M)*bitFactor k Y - (-1)^k*M*bitFactor k (-Y))`.

These are the polynomial congruences in ERH Lemma 19.3. They do not yet
construct the ordered, generally noncommuting slope-window factors of
Lemmas 19.1–19.2 or prove their slot cancellation, coefficient bounds,
circuit bounds, or tag/shift model correspondence.

## Dwork finite algebra (T24 arithmetic predecessor)

For every commutative ring R and all p : R and n : ℕ:

`p^(n+2)-1-(n+2)*(p-1)-p^n*(p-1)^2 =
  (p-1)*∑ i ∈ range n, ((2*p-1)*p^i-1)`.

Consequently, for real p ≥ 2 and n : ℕ:

`p^(n+2)*(p-1)/p^2 ≤ (p^(n+2)-1)/(p-1)-(n+2)`.

For every commutative ring R and p : ℕ, the literal Frobenius phase
separation is

`s*x*y - (s*x*y)^p + s^p*(x^p-z)*y^p = s*x*y-s^p*z*y^p`.

The slope comparison supplies the all-j polynomial inequality in ERH
§9.2.3. It does not assert Artin–Hasse integrality, a local valuation bound
for the splitting function, or pressure soundness for certificates.

## Finite based placed arrays (T01 predecessor)

Use finite coefficient arrays `(∀ s : S, A s) → R`, where S is a finite
site type, A s is a finite basis alphabet, and R is the independent
coefficient ring. A site placement `S → V` records geometric points;
coincident sites must be grouped by the exact dependent product of their
alphabets. A restriction uses an actual matrix at each grouped site:

`restrict f t y = ∑ x, t x * ∏ s, f s (y s) (x s)`.

Prove identity and composition for these maps, and their compatibility
with sums, coefficient homomorphisms and tensor products. Direct sums
use disjoint basis alphabets at each of a fixed nonempty support, with
mixed summand assignments zero. The shared label is the literal diagonal
array, and coefficient change never changes its alphabet. Quotients and
the tensor semiring may be added only after the actual relations and
operation congruences are proved; no spectral law package may stand in
for those proofs.

Initial concrete array interfaces (before implementation):

* `BasedTensor R A := (∀ s, A s) → R`.
* `LocalMaps R A B := ∀ s, B s → A s → R`.
* `restrict_id (t : BasedTensor R A) : restrict localId t = t`.
* `restrict_comp (f : LocalMaps R A B) (g : LocalMaps R B C) (t) :
  restrict g (restrict f t) = restrict (localComp g f) t`.
* `restrict_add f t u : restrict f (t+u) = restrict f t + restrict f u`.
* `mapCoefficient_restrict (φ : R →+* R') f t :
  mapCoefficient φ (restrict f t) =
    restrict (fun s b a => φ (f s b a)) (mapCoefficient φ t)`.
* `groupingEquiv (g : S → T) :
  (∀ s, A s) ≃ (∀ t, ∀ s : {s // g s = t}, A s.val)`.
* `reindex`, `tensor`, `directSum`, and `sharedLabel` must act on the
  concrete basis arrays just described. Identity, composition,
  scalar-change and constant/mixed-block behavior are exact equalities,
  not axioms in a law record.

Next operation-congruence module, frozen before bodies:

* `pushforward e t y = ∑ x, if (fun s => e s (x s)) = y then t x else 0`.
  This is the actual coefficient array for alphabet maps; maps need not
  be injective. It is intentionally different from coefficient change.
* `restrict_pushforward e f t : restrict f (pushforward e t) =
  restrict (fun s y x => f s y (e s x)) t`.
* `restrict_tensor f g t u :
  restrict (localTensor f g) (tensor t u) = tensor (restrict f t) (restrict g u)`.
* `restrict_directSum f g t u :
  restrict (localDirectSum f g) (directSum t u) =
  directSum (restrict f t) (restrict g u)`.
* `Restricts.tensor` and `Restricts.directSum` preserve the concrete
  witnessed restriction relation in both operations.
* `restrict_reindex e t : restrict (localReindex e) t = reindex e t`.
  Thus invertible basis reindexing is realized by actual local matrices.

Every family of alphabets remains finite. No scalar-field conclusion or
quotient semiring is introduced as a premise.

For `Geometry/TensorLaws.lean`, the next required laws are literal
associativity and commutativity of direct sum, its zero identities,
tensor-product unit/zero laws, and both distributive laws, each transported
through the explicit standard per-site alphabet equivalence. General
alphabet pushforward must first be proved to be an actual restriction,
to preserve coefficient addition, and to compose. These proofs may then
be used to build the quotient; they are not themselves a quotient axiom.

## Quotient semiring (T01, construction contract before implementation)

Bundle one finite alphabet per fixed finite site S and the actual
coefficient array into `FiniteTensor R S`. Define `FiniteTensor.Res` by
the previously constructed local-matrix restriction. Mutual restriction
is the setoid relation. `TensorClass R S` is exactly its quotient.

The zero representative uses the empty alphabet at every site and zero
coefficients. The unit uses one-dimensional alphabets and coefficient 1.
Addition is the actual disjoint-block direct sum, and multiplication is
the actual grouped product. The previously proved congruences make both
operations well-defined on this quotient.

The root `placed_tensor_semiring` will be a *constructed*
`CommSemiring (TensorClass R S)` instance, with each law proved by the
explicit alphabet equivalences from `TensorLaws`. It may use no law
record or assumed instance of that conclusion. Representation lemmas
must state that `tensorClass (FiniteTensor.add x y)` is class addition,
and similarly for zero, unit and multiplication. Quotient equality must
be equivalent to actual mutual local-matrix restriction.

This semiring at a fixed finite set of grouped sites does not itself
prove the asymptotic spectrum theorem or spectral separation (T02).
Movement/coincident-site regrouping requires its own actual local-map
compatibility proof before general placed-tensor price constructions.

Final zero/noncollapse API, frozen before its proof bodies:

* `FiniteTensor.zero_res_iff x : FiniteTensor.zero.Res x ↔ x.coeff = 0`.
* With nonempty site support, `FiniteTensor.Res.to_zero x :
  x.Res FiniteTensor.zero` and `tensorClass_eq_zero_iff x :
  tensorClass x = 0 ↔ x.coeff = 0`.
* For a nontrivial coefficient semiring,
  `tensorClass_zero_ne_one : (0 : TensorClass R S) ≠ 1`.

These identify zero with the actual zero coefficient array and exclude
a collapsed quotient model. Empty site support is not silently used for
the zero-bottom assertion.

## Upstream inspection

At `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`,
`TensorRate/Basic.lean`, `Placement.lean`, `Layout.lean`, and
`Semiring.lean` expose `Placements`, `ArrayLaws` and `SemiringSpectrum`
as propositional law packages. Their declarations alone do not prove
the instances. They are not imported as native suppliers. Any source
port will name its precise file and attribution and undergo a separate
transitive dependency audit. No upstream endpoint or foreign object is
part of this continuation.

## Ordered polarized windows (T33 source port; contracts before bodies)

The following low-level closure is source-ported from
`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, with the original
Apache-2.0 attribution and an exact source hash manifest. Its dependency closure
uses only Mathlib and the five native window modules. No `Criterion`,
`WindowTest`, `Pot`, spectral price class, activation input, or endpoint
is imported as a supplier. The irrelevant template part of upstream
`Definitions.lean` is excluded; the actual matrix mask is included.

Native namespace:
`Zeta23.Step4Compression.Native.TensorComparison.Digits.Window`.

The `Series α R` carrier is `Multiset α → R`, with polarized multiplication
defined by the full multiset antidiagonal sum. For every (possibly
noncommutative) ring R:

* The convolution operation has a proved `Ring` instance.
* `Series.D_mul x f g : D x (f*g) = D x f*g + f*D x g`.
* For actual pairwise commuting letters `T : α → R`,
  `Series.D_expo hc x : D x (expo T) = expo T * const (T x)` and its
  left-handed version.

For every finite cell type C, time map `t : C → ℝ`, threshold u and
matrices `T : α → Matrix C C R`, define the actual Newton iteration,
the stabilized coefficients `fast` and `slow`, and `window t a b T`.
Required universal roots:

* `coeff_iterate t u T n s (hs : s.card < 2^n)` equates both iteration
  coefficients to those of `fast` and `slow`.
* `sandwich t u T : fast t u T * expo T * slow t u T = 1`.
* `factorization t u T : expo T = fastFactor t u T * slowFactor t u T`.
* `onSide_fast`, `onSide_slow`, `onSide_fastFactor`,
  `onSide_slowFactor`: every positive-degree nonzero block has its
  declared signed-displacement slope; degree zero permits the unit.
* `D_window_fast t a b hc x` and `D_window_slow t a b hc x`: the exact
  two marked-slot formulas. Here `hc` requires pairwise commuting input
  letters; it does not require the cut matrices to commute.
* `X_mask t T (h : a ≤ u) L` and `Y_mask t T (h : u ≤ b) L` show that
  the marked insertion depends only on blocks above a, respectively
  below b.
* `insertWindow_eq t T hc x (hab : a ≤ b)` binds the explicit
  displacement-masked slot insertion to the actual derivative of the
  constructed window.

These are universal finite coefficient identities, valid in rings with
torsion. They do not by themselves prove the bit/window assembly,
coefficient/circuit bounds, or actual tag/shift model correspondence.

Native consequences to be proved from that constructed closure:

* `window_self t a T : window t a a T = 1`.
* `window_refine t a b c T :
  window t a c T = window t a b T * window t b c T`.
* `window_block_slope t T (hab : a ≤ b) (s : Multiset α)
  (hs : s.card ≠ 0) (hij : coeff s (window t a b T) i j ≠ 0) :
  (s.card : ℝ)*a ≤ t i-t j ∧ t i-t j < (s.card : ℝ)*b`.
* `window_slot_zero_of_below t T hc (hab : a ≤ b) x
  (h : ∀ i j, T x i j ≠ 0 → t i-t j < a) :
  D x (window t a b T) = 0`.
* `window_slot_zero_of_above t T hc (hab : a ≤ b) x
  (h : ∀ i j, T x i j ≠ 0 → b ≤ t i-t j) :
  D x (window t a b T) = 0`.

The coefficient versions quantify over every multiset of remaining slots;
they do not require any finite enumeration of cells, times, or letters.
