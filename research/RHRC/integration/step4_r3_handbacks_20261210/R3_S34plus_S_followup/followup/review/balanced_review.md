# Independent review: one-sided second-scale and actual balanced-window adapters

## Disposition

**No mathematical or quantifier defect found in the reviewed source.** The two scalar roots and four actual-function roots express the claimed implications without weakening the original balanced residual. This is a source and mathematical review, not a compilation, closure, alternate-kernel, or admission receipt. The parent is handling qualification separately.

Reviewed candidates: `OneSidedSecondScale.lean` and `ActualOneSidedTail.lean`; independent expectations: their two `Expected.lean` files. I also reviewed the accompanying derivation and scalar-control source. The relevant baseline definitions and receivers were compared byte-for-byte with commit `9f62bf89b4e86adcdfea155c2322859bed000bdd`; all six checked baseline files match that commit. Full paths and SHA-256 values are in `balanced_review_source_hashes.json`.

The supplied frozen-fixture commit resolves to `5910f2e5eb32977a90f491ced3a844f4c4701f43`. The hash manifest records whether the reviewed expectation files match their objects in that commit. This review makes no separate claim about chronological authorship beyond the retained commit evidence.

## 1. Scalar argument and boundary cases

Write \(K=10^6\). The first root assumes \(\alpha\ge0\), \(D\ge0\), an eventual lower tail \(-R(y)\le D y^{-\alpha}\), and

\[
\tfrac12-s\le K\alpha.
\]

For all sufficiently large \(x\), the proof establishes its conclusion simultaneously for every \(u\ge K\log x\). Indeed, \(\log x\ge0\), so

\[
-\alpha u\le-K\alpha\log x\le(-\tfrac12+s)\log x.
\]

The eventual tail is available at every such \(e^u\) after one first-scale threshold. Multiplication by the fixed nonnegative \(D\) gives precisely the claimed bound. The proof therefore controls the full original interval \([K\log x,(K\log x)^2]\), and in fact its entire upper half-line.

The non-strict exponent margin is correct: equality is allowed because \(D\) remains on the right. No coefficient-one absorption is asserted. The cases \(D=0\) and \(\alpha=0\) cause no defect; the latter is covered when \(s\ge1/2\). The specialization \(\alpha=1/2{,}000{,}000\) is correct for every \(s>0\). The generic lemma also permits the scalar endpoint \(s=0\) at that exponent, but the actual balanced target and actual adapters continue to require \(s>0\).

The derivation's paper-level converse is correctly scoped to the isolated uniform second-scale error bound with zero coefficient. For large \(y\), set \(x=y^{1/K}\) and \(u=\log y=K\log x\); then \(u\) belongs to the original interval once \(u\ge1\). This recovers the tail at exponent \((1/2-s)/K\). The claim is not a necessity theorem for the unrestricted balanced residual with nonzero \(A_x\). That distinction must remain in any summary.

## 2. Literal residual and quantifier order

The baseline `Common.balancedResidualAt` has the literal form

\[
\exists A_x\in[0,e^{K\log x}],\quad
\forall u\in[K\log x,(K\log x)^2],\quad
R_M(x)-R_M(e^u)+A_xR_1(e^u)\le Cx^{-1/2+s}.
\]

The actual receiver preserves this expression, both actual functions and their common prime. It chooses \(A_x=0\) before introducing \(u\). This is an admissible coefficient. The relevant tail has the correct sign, \(-R_M(e^u)\), and the modulus-one term disappears by multiplication by zero. No estimate, absolute tail, or sign assumption for \(R_1\) is used or inferred.

The first-scale input remains `PointwiseWindowGood s d`: one allowed prime \(d\), one fixed positive amplitude \(C\), and arbitrarily late **complete** intervals \([Y,Y^{3/2}]\). The lower-tail amplitude \(D\) and its threshold \(X\) are chosen before the horizon. For a requested horizon \(B\), using the original window hypothesis at \(\max(B,X)\) preserves the entire selected interval. The output amplitude \(C+D\) is fixed before \(B,Y,x,u\). No truncation, isolated first-scale point, or favorable second-scale selector replaces a universal quantifier.

The expanded expectations match this order, the modulus 18480, the modulus-one term, the factor \(10^6\), the exponent \(3/2\), and the upper second-scale endpoint. Their equivalence binders are explicit; I found no implication/equivalence-precedence defect or extra hidden hypothesis.

## 3. Exact nonvanishing hypothesis and contour exponent

The baseline `SevenEighthsNonvanishing` is exactly

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ},
  (7 / 8 : ℝ) < z.re →
  ¬ (χ = 1 ∧ z = 1) → χ.LFunction z ≠ 0
```

The fixture expands this same type. The exception excludes only the principal character at \(z=1\); it does not exclude every principal character or every character at \(z=1\). The hypothesis remains an explicit global premise over all nonzero moduli and all characters. The new roots do not prove, admit, or specialize it away.

The actual source theorem `primeError_power_tail_of_seven_eighths` concludes `FixedPowerTail (5/48) (primeError d M)`. Its prime, mod-eight and coprimality hypotheses are available for the same allowed prime at \(M=18480\). The candidate uses this literal exponent and obtains the one-sided tail by \(-R\le|R|\). The calculation

\[
10^6\cdot\frac5{48}=\frac{312500}{3}>\frac12
\]

is correct. No `EighthPowerTail`, exponent \(1/8\), or unconditional contour theorem is inferred.

## 4. Strongest legitimate claim and dependency boundary

Under the explicit `SevenEighthsNonvanishing` premise, for each fixed allowed-prime argument and each \(s>0\), the candidates identify `balancedGood s d` with the existing complete-window property `PointwiseWindowGood s d`. Their final root consequently identifies the literal S34S.08 supplier with the corresponding `CountRich` population of complete first-scale windows for every positive tolerance.

This is a conditional equivalence and receiving reduction. It supplies neither the global nonvanishing premise nor the rich first-scale population. It does not promote one prime to `CountRich`, change tolerances, prove affordability, or discharge the original supplier.

The balanced-to-pointwise direction explicitly reuses `pointwise_window_good_of_balanced`, whose baseline proof uses `m51_original_signed_window` and the actual polar inputs for both moduli. The new reverse direction uses the conditional 43/48 contour tail and coefficient zero. Accordingly, the combined equivalence is **not a Gamma-independence result**; the Gamma and retained-window qualification groups remain separate. Qualifying the two generic scalar roots cannot by itself qualify these project dependency chains or the four actual roots.

## Review action

No source change is requested. Preserve the above conditionality, endpoint and dependency qualifications in packaging. Exact Lean elaboration, independent expected-type comparison and required axiom/closure/kernel checks must be reported only from their own retained receipts.
