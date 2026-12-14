# R3-04 follow-up: actual periodic ramification and its integral saturation price

Status: mathematical derivation and source audit only. No Lean compilation, proof acceptance, fixture, candidate, or independent M48 supplier is claimed by this note. No source file was edited to obtain it. The main source read is the immutable local R3 S4 head `9f3451e5a729c85b3550183ef269ab6a4d1befab` in `/workspace/scratch/f681b5158220/repo`, extending assignment base `9f62bf89b4e86adcdfea155c2322859bed000bdd`.

The R3-02 delivery read is pinned by `/workspace/scratch/8b10e0060ffd/delivery/R3_B051_B052_manifest.json` and its verified delivery receipt to head `44964256cab43caaa705f900a0ddccfbbb4cb162`, tree `e968157a3b511dbddf66b42d7417970ad39f7dda`. Both local files say `branch_published: false`; this note does not upgrade those candidates to published or compiled suppliers.

## 1. Literal operators and local lattices

Write

* `V = D.Column`;
* `L = D.N - 1`, a positive natural number;
* `z_w = D.centralRep (D.centralGen w)` for `w : D.piPlaces`;
* `T = D.ramifyingOp Finset.univ = product_w (1 - z_w)`;
* `V0 = D.ramifiedColumns = range(T)`;
* `A = Data.integralColumns`, over the actual valuation subring `O = embValRing` at a fixed prime and place;
* `A0 = A intersect V0`, with `V0` regarded as an O-submodule of V;
* `B = T(A)`.

These are the actual source operators. In particular T is not introduced as an idempotent. `embValRing` is `(valuation.comap iota_p).valuationSubring`, not a discrete valuation ring with p as a uniformizer (`Lib/Adelic/CuspForms/ClassReps.lean`).

The central action is the restriction of right translation by the scalar finite adele `centralGen w`. The scalar lies in `maxCompactAt`, hence in `Kf`, by `Data.scalarFin_centralGen_mem`. Consequently every z_w and z_w inverse preserve A: the value at g is moved to gk, and `weylGauge_mul` together with `Kf_le_localLevel` identifies the two gauges. This is the same direct integral-translation calculation used in `IsShort.sub_translate`; no marked-index theorem is needed.

## 2. The actual finite period is N minus one

The new source lemma needed is

```lean
theorem Data.centralGen_column_period (w : D.piPlaces) :
  D.centralRep (D.centralGen w) ^ (D.N - 1) = 1
```

This does not follow from the primitive-order implication in `exists_centralGen` alone. It follows from the actual local data as follows.

1. `scalarFin_centralGen_mem` gives an integral unit at the place w. Its reduction lies in the multiplicative group of the residue field, which has N minus one elements, since `isSplitLevel_piPlaces` identifies that residue field's cardinality with N.
2. Finite-field Fermat gives `centralGen(w)_w ^ (N-1) = 1` modulo w. The source already uses the required pattern in `IsIwahoriEigen.char_pow_q_sub_one_eq_one`: `algebraMap_pow_card_pred_eq_one`, `residue_eq_iff_valuation_sub_lt_one`, and `card_ResField`.
3. `exists_centralGen` says the finite adele equals one away from w and its conjugate. No conjugate of w belongs to `piPlaces`, by `isSplitLevel_piPlaces.star_notMem`. Therefore at every other place dividing pi the same power is literally one.
4. The power is supported at places above N and lies in Kf. `mem_chosenLevel_of_supportedOn` puts it in `chosenLevel`.
5. The remaining last-row congruence in `mem_columnLevel` follows from step 2 at w and from step 3 elsewhere. The local valuation is discrete; the source conversion from a strict bound below one to a bound at `exp(-1)` is `lt_mul_exp_iff_le`, already used in `HeckeGL.mem_localCongruence_zero`.
6. Thus `scalarFin _ (centralGen w) ^ (N-1)` lies in `columnLevel 0`. Its action is the identity on the actual level space `D.Column`, whose level character is trivial. Rewrite the representation's `map_pow` to obtain the displayed endomorphism equality.

Only a period dividing L is needed. The central scalar adele itself need not have finite order in the full finite-adele group. Nor does `p != N` make L invertible in O: primes dividing N minus one must be retained.

## 3. Explicit integral polynomial inverse on the ramified range

For a commuting endomorphism z with z^L = 1, define the integral polynomial

\[
 Q_L(z)=\sum_{i=0}^{L-1}(L-1-i)z^i,
 \qquad H_L(z)=(1-z)Q_L(z).
\]

The coefficient subtraction is natural subtraction within i less than L. Direct telescoping gives

\[
 H_L(z)=L\,1-\sum_{i=0}^{L-1}z^i,
 \qquad H_L(z)(1-z)=L(1-z).
\]

All z_w commute because they arise from the commutative scalar unitary group. Put

\[
 Q=\prod_wQ_L(z_w),\qquad H=TQ=QT.
\]

Since `card_piPlaces = f`, the preceding identity gives

\[
 HT=L^fT,\qquad H|_{V_0}=L^f\,1,\qquad H(V)\subseteq V_0.
\]

Both Q and H preserve A. Therefore for every actual integral ramified column phi, the explicit preimage `Q phi` is integral and

\[
 T(Q\phi)=L^f\phi.
\]

The source-specific saturation conclusion is

\[
 \boxed{L^f A_0\subseteq B\subseteq A_0.}
\]

This is not a generic retraction assumption. It derives a literal inclusion for the actual `ramifyingOp` and `integralColumns`. Q is constructed independently of the prime, place, translate, twist, caller family, and q; its integral preservation holds at every place. The preimage need not remain ramified, which is exactly why B is T(A), not T(A0).

Locally let `kappa_p = f * v_p(N-1)`, using the usual exponent of p in the positive integer N minus one. The unit part of `L^f` can be removed in the actual O, yielding

\[
 p^{\kappa_p} A_0\subseteq B\subseteq A_0.
\]

If p is coprime to N minus one, this proves B equals A0. For resonant primes the displayed power is an explicit safe bound; it is not asserted minimal. A separate proof of freeness of the actual central action could strengthen this to equality even at resonant primes, but no such freeness is assumed here.

## 4. A genuine whole-source determinant price

Let r be the complex dimension of V0. A has a finite free integral-coordinate model of size `finrank Complex D.Column`, as used explicitly in `Columns.hasType_markOperator`: the model is the actual `freeLevelEquiv` at class representatives, together with the pointwise Weyl-integrality equivalence. This part of that proof does not use its final HasType conclusion.

The finite-rank saturated intersection A0 has an O-basis of size r without requiring O to be discrete or Noetherian. One precise available route is:

1. Apply `Filling.exists_basis_matrix` to V0 in the above complex coordinate model.
2. Apply `IsValuationPair.exists_isPrimitiveMatrix_mul` with the actual valuation subring O and `isValuationPair_valuationSubring`.
3. The resulting complex basis matrix has integral entries and an integral left inverse. Hence its O-span is exactly the intersection of its complex span with the integral coordinate lattice. This identifies A0 with O^r.

Applying the diagonal matrix `L^f * identity` to this O-basis, then `IndexDvd.of_det_dvd`, gives the actual source statement

\[
 \boxed{\operatorname{IndexDvd}(A_0,T(A),L^{fr}).}
\]

Equivalently the local divisor can be p to the power kappa_p times r, after removing the unit part. It holds for every finite caller family in A0, including repeated, dependent, and empty families; r does not become the caller list length. The integral-basis argument must be formalized if the rank r version is delivered. A simpler bound using the full column rank is available directly from the actual free column coordinates and pullback along the saturated subspace.

This is an index bound to the literal ramifying integral image, not yet an index bound to the physical theta-integral row lattice. No premise currently shows that the whole of T(A) maps to that physical lattice at the retained scale at every exceptional served prime. This source theorem must therefore not be reported as `M48Normalization.index_bound` or an original S4 discharge.

## 5. Restricting the actual marked filtration with a quantified error

Let Y be the actual marked product

```lean
(Lambda.attach.toList.map hLambda.1.markOperator).prod ^ D.m
```

and for a natural cutoff a put

\[
 K_a=(Y(A)+p^aA)\cap V_0,
 \qquad J_a=Y(A_0)+p^aA_0.
\]

Each actual `markOperator` is a scalar times a restricted `heckeSplit` (`JetExponentBound.lean`). A central right translation commutes with every right translation entering that Hecke sum. This follows directly by `map_heckeSplit` and `commute_scalarFin`, not from a final marked-index supplier. Hence Y commutes with every z_w and with H, and it preserves V0.

The actual source identity is the sandwich

\[
 \boxed{L^f K_a\subseteq J_a\subseteq K_a.}
\]

For the left inclusion write phi = Yu + p^a v in K_a and apply H. Because H phi = L^f phi and Hu,Hv lie in A0,

\[
 L^f\phi=Y(Hu)+p^aHv\in J_a.
\]

This argument does not need the marked operator's HasType bound. Indeed it does not need a separate proof that Y preserves A: for safe quotient language one may intersect both K_a and J_a with A0. The proof of `J_a <= K_a` only needs preservation of the ramified complex subspace. If one uses that these are sublattices of A0 without taking the extra intersections, preservation of A is an additional retained input and should be listed.

At a fixed prime/place the left multiplier can be replaced by p^kappa_p. In the nonresonant case kappa_p = 0, the sandwich becomes the previously missing exact restriction equality. For resonant primes it provides an explicit bound on the discrepancy rather than a false equality.

The same sandwich survives adding the actual kernel `ker ((q : Complex) * D.projectedPoincare 1)` because that kernel is a complex subspace and is closed under every scalar and its inverse. Thus the literal restricted-Y source-depth function is between the K-depth and the K-depth plus kappa_p. A determinant bound based on restricted layers can absorb at most an additional kappa_p times r, or kappa_p times its actual surviving rank if that rank model is separately established. This latter refinement is not being assumed.

## 6. Exact aggregate price and the existing budget

The coefficients kappa_p are fixed before all places and twists. For every finite set U of natural numbers, setting kappa to zero at nonprimes,

\[
 \sum_{p\in U}\kappa_p\log p
 \le f\log(N-1).
\]

Equality holds when U contains all prime divisors of N minus one. The actual source bounds imply

\[
 f\log(N-1)\le f\log N\le30fm\log b.
\]

Furthermore `Data.le_of_hasLogBound`, with the existing bounds for m and a, gives `30*m <= a`. The definitions are `a >= x*b`, `m <= 2*sqrt(x)`, and the scale separation is far stronger than needed. Consequently

\[
 \boxed{f\log(N-1)\le fa\log b
 =\frac{\mathrm{budget}}{(\log b)^2}.}
\]

The exact bound `30fm log b` is preferable when tracking residual budget. The looser displayed ratio shows that the ramified restriction tax is small relative to the original budget. For a finite translate set t the straightforward whole-source transfer charges `card(t) * r * f log(N-1)`; the original row contract allows `card(t) * dim(Column) * budget`.

This is a new positive tax. It cannot be added merely by citing the old inequality that the allowed-loss sum is at most the full budget. However, the actual definitions leave enough room for a fresh combined scalar-budget theorem, by the following direct estimate.

Write `Lb = logB`, `L1 = logX1`, and let H be the harmonic sum through floor(x1). An ordinary prime contributes at most `1/p` to the reciprocal weight. A short prime satisfies `p = m*c - 1` or `p = m*c + 1`, with `1 <= c <= floor(x1)`; since m is at least 10000, each progression has `m/p <= 2/c`. Counting both progressions plus the ordinary terms gives total reciprocal weight at most `5*H`. All these primes have `log p <= L1`, and `H <= 1 + L1`. Consequently, with the level-N term included exactly once,

\[
 \sum_p\operatorname{allowedLoss}(p)\log p
 \le 15fa\,Lb^2\,L1(1+L1)+120fm^2b\,Lb
 \le 15fa\,Lb^2\,L1(1+L1)+480fa\,Lb.
\]

The second inequality uses the literal source bounds `m <= 2*sqrt(x)` and `a >= x*b`. Adding the saturation charge yields

\[
 \sum_p\operatorname{allowedLoss}(p)\log p+f\log(N-1)
 \le fa\,[15Lb^2L1(1+L1)+481Lb].
\]

The actual scale conditions imply `Lb >= L1^6` and the much stronger lower bounds needed for `60*L1*(1+L1) <= Lb` and `1924 <= Lb^2`. These two inequalities put the last expression below `budget/2`, and hence below the original budget. All sums can be restricted to an arbitrary finite set U. Thus a new exact combined finite-set theorem is feasible without assuming any unused reserve from the old theorem. This is only a scalar-budget derivation until it is formulated and checked in Lean; it does not supply the missing marked physical layer bound.

The level-N Fourier charge remains charged once in this combined estimate. No choice or modification of q or of the Archimedean spanning set S occurs in this derivation.

## 7. Dependency and claim boundary

Direct source ingredients: `isSplitLevel_piPlaces`, `card_piPlaces`, `scalarFin_centralGen_mem`, `mem_chosenLevel_of_supportedOn`, `mem_columnLevel`, `centralRep`, `ramifyingOp`, `ramifiedColumns`, actual level-space invariance, integral right translations, actual definition of `markOperator`, `map_heckeSplit`, scalar centrality, actual free level coordinates, valuation-pair primitive matrix arguments, `IndexDvd.of_det_dvd`, `log_N_mem_Icc`, `budget`, and the existing parameter magnitude bounds.

The old `exists_indexDvd_Bmu_divisible`, `IsMarked.hasType_prod_markOperator_pow`, selected-witness extraction, and any final short-index supplier are not proof inputs to the periodic polynomial or saturation derivation. R3-02's layer/quotient bridge remains candidate/uncompiled and its exact missing small layer-mass estimate remains missing. This note does not prove a new independent physical cap, any physical optimality statement, the common-scale M48Normalization, the other ten S4 units, or closure of Step 4/C1/RH.

Recommended next literal theorem family, subject to fixture freezing before candidate code: actual central finite period; actual integral ramifying saturation; actual whole-source IndexDvd into the ramifying image; actual marked restriction sandwich; place-uniform aggregate logarithmic saturation price, preferably with the fresh combined allowed-loss bound. Each theorem should retain the literal actual operators rather than accepting a generic projection or saturation premise.
