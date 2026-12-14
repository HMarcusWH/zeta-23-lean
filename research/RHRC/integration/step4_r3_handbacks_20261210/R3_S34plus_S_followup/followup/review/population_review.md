# Independent mathematical review of the R3-05 population note

**Reviewed report:** `followup/population/POPULATION_ARGUMENT.md`  
**Reviewed report SHA-256:** `fac0bf574963dfc74c009465a75526f4ef24f5e35ed24b0c8dce70f81fc3d4f1`  
**Reviewer scope:** derivation, exact hypotheses, quantifiers and source compatibility.  
**Disposition:** the principal mathematical chain is sound as a paper derivation, with the two small precision clarifications below. This review is not Lean execution, a full dependency/axiom audit or supplier admission.

## 1. Findings requiring small wording/domain clarifications

1. **Section 4, rejection of a specified fixed amplitude.** The inequality (4) and its positive exponent are correct. To refute a particular fixed amplitude C, choose the final threshold so that the right-hand side exceeds C+a, where a=1/3840. Exceeding a alone establishes Q_s>0 and guarantees that the positive maximum comes from an actual sample; the additional C+a threshold establishes Q_s>C. Both follow from the same divergence, but the stated order should be explicit.

2. **Section 6, arbitrary positive null sequence.** The delivered grid interpolation is stated for 0<s<=1/2. If the population hypothesis is only s_i>0 and s_i->0, discard a finite initial segment and use the reindexed tail, on which every s_i<=1/2, before claiming the entire null sequence transfers to Good_(3s_i). Alternatively assume all s_i lie in the stated grid domain. Equation (9) is already valid as written: its chosen index satisfies s_i<delta<1/2. The subsequent energy-null-sequence sentence needs this harmless reindexing qualification.

Optional terminology clarification: Q_s is a nonnegative one-sided finite maximum, not a norm in the technical vector-space sense. A nonzero negative function may have Q_s=0. “Positive grid maximum” or “one-sided amplitude” avoids that ambiguity; none of the argument relies on norm axioms.

These observations do not invalidate the principal estimates or require changing an original target.

## 2. Source-specific normalization and full-window checking

I read the supplied snapshots of the actual `PrimeErrorSource.lean`, `CompleteWindow.lean`, `R2CharacterEnergyObstruction.lean`, `BadDensity.lean`, `R3SnapshotSaturation.lean`, and the confinement receiver. I also compared the definitions against the delivered mesh construction and the already inspected actual prime-error identity. This is a bounded source review, not independent authentication of every inventory entry or a fresh hosted-repository readback.

The allowed class is correctly preserved as d=9239 modulo 18480. The error retains its logarithmic-derivative constant. The weighted source is x*primeError(d,18480,x); dividing the positive-part square of this source by x^2 on a positive interval gives exactly the square of the positive part of primeError.

The grid has K+1 finite indices, including index zero and the clipped terminal sample. For Y>=2, all sample positions are positive and in the original closed interval. Its finite maximum Q_s is well-defined and nonnegative. Every sample upper follows by multiplying its normalized inequality by a positive power. The interpolation leaf accepts a nonnegative sample coefficient, so Q_s=0 is not an omitted case. The transferred coefficient Q_s+a is strictly positive.

The exact integral receiver in `energy_upper_of_pointwise_premise_complete_window` requires an allowed prime, Y>=2, s>0, C>=0, and the complete pointwise bound. In the intended allowed-prime scope all these premises are present. It gives

E_d(Y) <= C^2 (Y^(3s)-Y^(2s))/(2s).

Taking C=Q_s+a reproduces (1), including the factor 1/(2s) and the subtracted lower endpoint. No factor of x or 2 is lost. For fixed grid amplitude C_d, the energy amplitude (C_d+a)^2/(2s) is fixed and strictly positive before every horizon. The inclusion G_s into Good_(3s) is therefore valid. The reverse implication is neither used nor established.

## 3. Exponent and zero-obstruction audit

The source `eventual_weighted_energy_growth_of_untwisted_zero` has exactly the declared hypotheses used in the report: an allowed fixed prime d; an actual untwisted entireL zero; 1/2<b<Re(rho); closed finite-height avoidance at |Im(rho)|; and 0<h<3(Re(rho)-1/2). Its conclusion is eventual growth on every sufficiently late complete window. The report correctly uses eventual, not merely cofinal, lower bounds.

For delta=Re(rho)-1/2>0, the existing nonvanishing at Re(rho)>=1 supplies delta<1/2. For 0<s<delta and

0<e<(3/2)(delta-s), h=3delta-2e,

we have h>3s>0 and h<3delta. Combining the energy estimates yields

(Q_s+a)^2 >= 2s Y^(h-3s).

Because Q_s+a>0, taking square roots is legitimate and gives the coefficient sqrt(2s). The exponent is

(h-3s)/2=(3/2)(delta-s)-e>0.

Thus (4) is correct. Its threshold may depend on the fixed prime, zero, s and e. No boundary conclusion at s=delta follows or is claimed. Once the amplitude clarification in item 1 is made, the finite maximum supplies an actual violating sample for every sufficiently late grid; the index may depend on Y without changing the prime.

No SevenEighthsNonvanishing hypothesis occurs in the cited obstruction declarations. This observation is about the inspected declared source chain; it does not substitute for formal transitive qualification.

## 4. Counting exponent and cutoff synchronization

The source `bad_count_power_saving` chooses

eta_0=min(1,(b-1/2)/9)/2, eta=eta_0/2.

For b=1/2+delta/2 and 0<delta<1/2, the minimum is delta/18, so the final saving eta=delta/72 is correct. It lies strictly between zero and one. Choosing CountRich epsilon=eta/2 produces the stated contradiction after a cutoff with X^(eta/2)>C_0. The coefficient and cutoff remain height-dependent; no uniform all-height bound has been inferred.

The finite-snapshot argument retains the essential quantifier order:

fixed positive amplitude function, then finite prime cutoff X, then a horizon H(X), then every Y>=H(X).

Only finitely many prime thresholds are synchronized. The energy amplitude B_d=(A_d+a)^2/(2s) is strictly positive for every allowed prime and is chosen before X and Y. The exact R3-06 saturation declaration supports this use. Its strict energy-failure inequality excludes every avoided prime from a passing grid, because grid passing gives the opposite non-strict energy inequality. The original source includes H(X)>=max(X,2), so later grid domains are valid.

Equation (8) is consequently justified. It does not bound H(X), assert that H is monotone, or control arbitrary independently cofinal schedule pairs. The normalized fraction argument uses a cofinal subsequence of allowed-rich cutoffs and then chooses the windows beyond H(X_n). Its exponent -delta/144 and positive denominator are correct.

## 5. Strength of the positive population obligation

The null-sequence obstruction yields actual fixed-modulus, all-height untwisted nonvanishing in (9), after choosing a sufficiently small tolerance for any proposed displaced zero. The report does not reverse this implication or claim that RH supplies the quadratic-twist grid population.

After the finite-tail reindexing in item 2, the energy populations at exponents 3s_i form a positive null sequence with the unchanged complete windows and fixed amplitudes. The source `rh_of_countRich_cofinal_exponents` is a valid conditional receiving path for precisely that hypothesis. This is not an independent proof of that hypothesis.

The sufficient recurrent-snapshot criterion (10) is also correctly quantified. At a fixed finite cutoff, a prime outside the static cofinal grid-good set eventually fails the full grid at the already chosen positive amplitude. A finite maximum of these thresholds can be selected before applying the arbitrarily-late snapshot count. The surviving snapshot primes are then in the static good population. The report correctly notes that individually cofinal good-prime windows need not synchronize to prove the converse.

## 6. First scale versus second scale

The first-scale frontier s>=1/2-alpha derived from a fixed absolute power tail is correct. For alpha=5/48 this is s>=19/48, leaving the requested range 0<s<3/8 untouched. The closed-eighth source under its same explicit nonvanishing premise gives the boundary s>=3/8 only. The elementary positive-power diagnostic correctly shows that the tail and one-sided transport law alone do not improve this frontier; it is properly labelled non-arithmetic.

This is compatible with the new follow-up second-scale adapter. The factor 10^6 in u>=10^6 log x makes the same 5/48 tail ample for the second-scale negative error at every s>0. That does not improve the first-scale population bound. The newer adapter provides a direct weaker-tail route that avoids demanding the stronger closed-eighth input at that step; it should not be described as the first logically possible Family003-to-balanced join when a stronger closed-eighth source route also exists.

## 7. Final review boundary

The estimates are source-faithful paper compositions. The old mesh candidates, character-energy source roots, finite-cutoff peer roots and analytic suppliers retain their actual independent qualification statuses. This review ran no Lean process, introduced no new source theorem, edited no source repository and proved no positive all-small-tolerance population.

**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.**
