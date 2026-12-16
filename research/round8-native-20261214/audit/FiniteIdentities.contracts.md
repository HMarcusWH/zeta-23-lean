# Frozen finite-identity contracts

Frozen before implementation on 2026-12-14. These declarations are narrow
instances of the actual bit polynomial in ERH Lemma 19.3 and the Round 8
finite controls. They do not prove general-k identities, tag/carry estimates,
tensor comparison, or T33.

Namespace: `Zeta23.Step4Compression.Native.TensorComparison.Digits`.
Shared implicit parameters: `{R : Type*} [CommRing R]`.

```lean
def bitPolynomial (k : ℕ) (x : R) : R :=
  ∑ u ∈ Finset.range (2 * k),
    if k ≤ u then
      (Nat.choose (2 * k - 1) u : R) *
        x ^ u * (1 - x) ^ (2 * k - 1 - u)
    else 0

theorem bit2_zero_multiplicity (x : R) :
  bitPolynomial 2 x = x ^ 2 * (3 - 2 * x)

theorem bit2_one_flatness (x : R) :
  bitPolynomial 2 x - 1 = -(1 - x) ^ 2 * (1 + 2 * x)

theorem bit2_idempotent_taylor (M Y : R) (hM : M ^ 2 = M) :
  bitPolynomial 2 (M + Y) = M + 3 * (1 - 2 * M) * Y ^ 2 - 2 * Y ^ 3

theorem bit3_zero_multiplicity (x : R) :
  bitPolynomial 3 x = x ^ 3 * (10 - 15 * x + 6 * x ^ 2)

theorem bit3_one_flatness (x : R) :
  bitPolynomial 3 x - 1 = -(1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2)

theorem bit3_idempotent_taylor (M Y : R) (hM : M ^ 2 = M) :
  bitPolynomial 3 (M + Y) =
    M + 10 * Y ^ 3 - 15 * (1 - 2 * M) * Y ^ 4 + 6 * Y ^ 5

theorem dwork_first_tight_slope (p : R) :
  (p ^ 2 - 1) - 2 * (p - 1) = (p - 1) ^ 2
```

The polynomial definition is the sum over `u = k, ..., 2*k-1`, with zero
terms for `u < k`. In particular it is not an unrelated surrogate polynomial.
The archived generator is
`round8/erh/controls/generate_erh_controls.py` in the supplied
`Encabulator-Round8-Analytic-Closure-2026-12-14(1).zip`. The original generator
also includes k = 4, 6, 8 and other controls; those remain outside this file's
contract.

No proof bodies were written when this contract file was frozen. Root is to
write independent expected-statement fixtures from this record.
