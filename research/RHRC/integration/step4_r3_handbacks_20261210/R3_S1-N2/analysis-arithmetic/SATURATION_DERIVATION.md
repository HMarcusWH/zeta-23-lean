# R3 S1–N2: actual finite-cutoff snapshot saturation

## Scope and status

This is a new conditional restriction on the actual arithmetic snapshots. It
does not prove an independent S1 supplier or assert the existence of an off-line
zero. The two new Lean roots are candidates pending the recorded qualification
gates. The normalized estimates below are paper derivations from the displayed
finite-cutoff inclusion and the unchanged baseline population results; they
are not additional Lean-checked roots.

Exact common base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
Fixture freeze: `a2e090ce2c8bd26dc65d272830044cad1913e87c`.
Candidate module: `Zeta23/Step4Compression/Weighted/S1/R3SnapshotSaturation.lean`.
Expected module: `verification/step4-pr333/r3-s1-n2-20261210/ExpectedSaturation.lean`.

## 1. Data and statement

Fix an untwisted character χ modulo 18480 and a zero ρ with
δ = Re ρ − 1/2 > 0. Fix 1/2 < b < Re ρ, T = |Im ρ|, and
0 ≤ κ < 3δ. Fix a positive amplitude A_d for each allowed prime before
choosing a cutoff or horizon. Let

* A(X) be the actual allowed prime labels d ≤ X;
* B be the actual finite-height twist exceptional population `Bad b T`;
* S(X,Y) = `energyBadSnapshot κ A X Y`;
* Q(X,Y) = A(X) \ S(X,Y), equivalently the allowed d ≤ X satisfying
  E_d(Y) ≤ A_d Y^κ.

The new finite-cutoff root proves there is a function H:ℕ→ℝ, with
H(X) ≥ max(X,2), such that for every X and every Y ≥ H(X),

    A(X) \ B ⊆ S(X,Y), hence Q(X,Y) ⊆ B.

The new counting root proves

    ∃ η∈(0,1), C>0, X₀, ∀ X≥X₀, ∀ sufficiently large Y,
      #Q(X,Y) ≤ C X^(1−η).

The eventual Y threshold may depend on X. The coefficient C and exponent η
come from the actual BadDensity theorem and are independent of X and Y.

## 2. Proof and novelty

Round 2 proves `not_good_of_untwisted_zero` for each allowed prime avoiding
the rectangle. The baseline exact negation of Good then gives
E_d(Y) > A_d Y^κ for all sufficiently late Y. For each fixed finite collection
of prime labels d ≤ X, intersect these finitely many eventual sets. Choosing
the resulting threshold and enlarging it by max(X,2) gives H(X).

At Y ≥ H(X), any allowed prime passing the snapshot must fail avoidance.
Comparing the genuine natural prime labels in the cutoff with the labels
counted by `Bad b T` proves #Q ≤ N_Bad(X). Apply the existing exact
power-saving estimate for Bad.

Round 2 bounded the population with infinitely/cofinally many good horizons
and proved unnormalized bad mass divergence on every cofinal schedule pair.
The new root instead bounds **every sufficiently late actual snapshot after
each fixed cutoff is chosen**. It therefore supplies the cutoff-dependent
threshold needed to analyze normalized averaging. It does not merely repeat
the Good-population counting conclusion.

The finite-cutoff root reuses R2's actual signed-pole and energy lower chain;
it does not rederive it, change the error function, or use an old arithmetic
upper. A full exported type/value/structural/instance dependency cut is still
required to authenticate that intended exclusion.

## 3. Weighted normalized saturation

Write w_d = log(d)/d > 0, W(X) = Σ_{d∈A(X)}w_d, and
M(X,Y) = Σ_{d∈S(X,Y)}w_d. The actual Bad population has finite weighted
mass K = Σ_{d∈B}w_d. To prove this without reversing MassInf⇒CountRich:
if its mass were nonsummable, MassInf⇒CountRich would contradict
BadDensity's power-saving count using `countRich_not_subset_power_saving`
with G = B. Thus its mass is summable. Nonnegativity bounds each of its
finite subsums by K.

The inclusion Q(X,Y) ⊆ B yields, whenever Y ≥ H(X),

    0 ≤ W(X) − M(X,Y) = Σ_{d∈Q(X,Y)}w_d ≤ K.

For W(X)>0 this gives the explicit normalized bound

    1 − K/W(X) ≤ M(X,Y)/W(X) ≤ 1.

The unchanged theorem `m26_allowed_massInf` says the actual allowed mass is
nonsummable. Since these increasing finite prime cutoffs exhaust its support,
W(X) tends to infinity. Therefore for **any** X_n→∞ and any horizon schedule
satisfying Y_n≥H(X_n) eventually, the normalized bad fraction tends to one.
There is no asserted numerical growth estimate on H(X), and no conclusion
about this fraction along arbitrary independently cofinal X_n,Y_n.

This also gives the iterated-limit interpretation: first take late horizons
at a fixed cutoff, then let the cutoff grow. It does not justify exchanging
those two operations.

## 4. A quantitative count fraction along rich cutoffs

The unchanged `m26_allowed_countRich` supplies, for ε=η/2, arbitrarily large
cutoffs X with N_allowed(X) ≥ X^(1−η/2). Choose X_n≥max(n,X₀,2) from this
cofinal set. For all Y≥H(X_n),

    #Q(X_n,Y)/N_allowed(X_n) ≤ C X_n^(−η/2),
    #S(X_n,Y)/N_allowed(X_n) ≥ 1 − C X_n^(−η/2).

The denominator is positive from the displayed count lower bound. This
algebraic rate uses only CountRich of the actual allowed progression; it does
not import a stronger prime-number-theorem asymptotic.

The BadDensity proof body chooses η = (1/4)min(1,(b−1/2)/9). Setting
b=1/2+δ/2, with δ<1/2 from `entireL_ne_zero` on Re≥1, gives η=δ/72 and
the displayed normalized count deficit C X_n^(−δ/144). This explicit numeric
substitution is a paper extraction from the unchanged proof body. The new
Lean root exports existential η,C, not a separately checked δ/144 theorem.

## 5. Why horizon domination cannot be omitted

An abstract model with labels j≥1, weights 1/j, fixed amplitudes 1 and

    E_j(Y) = 0 for Y<j, and E_j(Y)=Y^(κ+1) for Y≥j

has no Good labels. Each fixed label is eventually bad, and the natural
finite-cutoff uniform threshold is at least X. Take X_n=2^n and Y_n=n+1.
Then the bad mass is the harmonic sum through n+1, which diverges, while
the available mass is the harmonic sum through 2^n. Their ratio tends to
zero because log(n+1)/(n log 2)→0. The snapshot good share tends to one
in counting measure. These schedules violate Y_n≥H(X_n).

This is an abstract countercontrol of the missing uniformity inference,
not an example of the actual primeError or signed arithmetic pole data.
It shows why the old unnormalized divergence and the new fixed-cutoff
saturation do not establish an arbitrary diagonal normalized statement.

## 6. Restricted endpoints remain unchanged

For a fixed allowed d, a fixed C≥0 and an actual one-sided bound
primeError(d,18480,x) ≤ C x^(s−1/2) throughout the complete window, the
unchanged receiver proves for s>0 and Y≥2:

    E_d(Y) ≤ C²/(2s) · (Y^(3s)−Y^(2s)) ≤ C²/(2s) · Y^(3s).

Thus an actual eventual C_d x^(−1/8) upper yields the closed range
κ≥9/8, with amplitude (4/3)C_d² and the lower-endpoint subtraction
Y^(9/8)−Y^(3/4). An actual eventual C_d x^(−5/48) upper yields κ≥19/16,
with amplitude (24/19)C_d² and subtraction Y^(19/16)−Y^(19/24).
The same fixed prime and coefficient must be selected before the horizon.
No assertion at κ=3δ or κ→0 follows from these restricted endpoints.

## 7. Exact remaining arithmetic obligation

These results constrain a normalized-snapshot proof. A full S1 supplier still
needs actual unbounded snapshot-good budgets at cutoffs fixed before
arbitrarily late horizons, with a fixed positive amplitude for each such
finite cutoff; or a different independent selected-prime arithmetic estimate.
Under the assumed zero, the fixed-cutoff good mass is bounded by the same
finite K for all cutoffs after their respective horizons, so such an unbounded
budget cannot hold. No new arithmetic upper premise has been discharged here.

No source in S2, contour, residue or other lanes was changed. No original
unit, terminal, supplier, registry, seal, or source pin was modified or promoted.
