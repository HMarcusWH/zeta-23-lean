# Final analytic implementation-status review

14 December 2026. This review compares the continuation `README.md` and analytic rows of `IMPLEMENTATION_STATUS.json` with the frozen original work-package contracts, `ENERGY_CONTRACTS.md`, `ENERGY_AUDIT.md`, the native declarations, and the independent expected consumers. No Lean source or expected fixture was changed or recompiled by this review. All nine owned energy-source hashes still match `ENERGY_EXTRACTION_PROVENANCE.json`.

## Verdict

The A01–A08 `IMPLEMENTED_MATHEMATICAL_CONTRACT` descriptions are supported at the literal theorem-statement level described in the status file. A09 and A10 are correctly marked as missing mathematical suppliers; A11 and A12 are correctly marked partial. The README does not assert the displacement-dependent energy upper bound, exact growth limit, subpower energy, zero exclusion, or RH.

These implementation classifications are separate from package admission. The first status read showed `PENDING_FRESH_RUN`; the final read during this review reports `PASS` at `LOCAL_OR_CI_NATIVE_CONTINUATION_ONLY`. `proof_acceptance` remains false and `closed_work_packages` remains empty. The combined execution receipt is owned by the root/runtime qualification pass. This semantic audit neither reruns nor replaces it.

## Contract-to-proof cross-check

| Package | Implemented statement checked | Independent consumer evidence |
| --- | --- | --- |
| A01 | Literal positive-index Möbius prefix, fixed odd/even tails, both repair intervals, zero guards and rational-to-real coefficient correspondence | `Round8SourceExpected.lean` checks the constructors and transport equations; `Source.lean` also explicitly proves `rawWeight_cutoff_zero` and `repairedWeight_zero`. |
| A02 | Actual raw total/moment formulas and complex odd/even Dirichlet recurrences at every natural cutoff, including zero; exact natural halving, zero tail, summability and complete finite-support `tsum` | `Round8AnalyticExpected.lean` and `EnergyCompletionExpected.lean` |
| A03 | Explicit unique two-block repair, mass `−2`, reciprocal moment zero, repair gap at least `1/12`, fixed-parameter coefficient cap, and cap `49` on all three basis sources | `Round8SourceExpected.lean` and `Round8AnalyticExpected.lean` |
| A04 | Actual prefix cancellation on `[1,J+1)`, global bound, periodicity, unit-cell identity, interval integrability and continuous integral mean zero over `(2J)!` | Baseline analytic consumer plus `EnergyExpected.lean`; the separate interval-integrability theorem and combined source theorem are present in `ContinuousMean.lean`. |
| A05 | Full positive-index energy `HasSum`, summability, full-half-line integrability/equality and strict positivity; signed cross-energy convergence and its absolute version | `EnergyExpected.lean` checks physical index `k=n+1`, denominator `(n+1)(n+2)`, real Lebesgue measure and `Ioi 1` independently. |
| A06 | Actual complete Mellin transform for `Re(s)>0`, `s≠1`; entire Dirichlet polynomial with real coefficients; punctured zeta-product limit equal to `W′(1)` | `MellinExpected.lean` checks the inner real casts, integrability, complete scaled fractional-part integral, source balance, transform and punctured limit. |
| A07 | Actual log-residual in `L1∩L2`, physical energy identity and full-height Plancherel formula with `1/(2π)` and `1/4+t²` | `PlancherelExpected.lean` fixes the Fourier phase, positive log domain, transform, line norm, complete-frequency integrability and equality. |
| A08 | Literal actual-zero lower bound with positive constant, exact tail `J+1`, every positive even scale, and the positive dyadic sequence `2^(n+1)` with divergence | `ZeroDetectorExpected.lean` checks the actual `riemannZeta ρ=0` equation, `1/2<ρ.re<1`, complete tail integrals, weighted inequality, constant and dyadic consequences. |

The analytic source hypotheses remain `0 < J` and `Even J` where the repair equations are needed. They cover all intended dyadic levels starting at `J=2`. The complex finite parity statements have no half-plane hypothesis and include `N=0`. Cross-energy statements quantify over two real parameter pairs at the same cutoff `J`; the README's cross-term description is read in that fixed-cutoff scope.

The phrase “cofinal A08 receiver” must retain its stated scope: the code gives the positive-power lower bound at every intended scale and dyadic divergence for a fixed actual right zero. There is no separately packaged theorem in this continuation concluding RH from a hypothetical cofinal subpower supplier. The power lower bound is the mathematical input for such a receiver; divergence by itself is weaker than an obstruction to all subpower growth. The README and status row explicitly state the proved divergence, and no terminal theorem is claimed.

## Exact remaining analytic boundary

**A09.** For the actual zero real-part supremum `Θ<1`, every fixed `σ₀>Θ` and every `η>0`, one constant must bound the removable reciprocal zeta function uniformly over **all** `σ≥σ₀` and **all** real heights by `(2+|t|)^η`. The logarithm must be normalized by the Euler product. The Borel–Carathéodory/three-circles step, conversion of its sublinear logarithmic growth to every positive height loss, bounded-height compact control, and removable reciprocal value zero at the pole remain missing. A fixed polynomial loss or a conditional logarithmic-derivative estimate does not supply this contract.

**A10.** The object remains the sharp finite Möbius Dirichlet sum at `s=1/2+it`, with half-integer `X=N+1/2`, truncation height `U=X²`, and kernel `X^z/(z ζ(s+z))`. The scalar truncated-kernel error, its actual Möbius sum, half-integer near-cutoff estimate, zero-free rectangle, and both horizontal edges must give constants uniform in the external height `t`. The target loss is the prescribed `r` in the cutoff and `r/8` in height. Smoothed ramp inversion and edge estimates supplied as premises are not this theorem.

**A11.** The finite parity algebra is available. The analytic estimates for `M(N)`, the reciprocal-weight tail at `s=1`, both actual repair magnitudes, and the entire repaired `W_J` are still absent. They must be obtained from the missing sharp analytic estimates with the fixed-parameter quantifiers intact.

**A12.** `EnergyUpper.lean` proves the actual endpoint estimates

\[
E_J\le\frac{B_J^2}{J+1}\le(2C_{o,e}+1)^2J.
\]

The second inequality in the README's displayed chain is supported by the proof's explicit intermediate bound on `B_J`; it is not merely inferred from two unrelated upper bounds. This supplies the elementary `Θ=1` branch. It does not supply, for every `ε>0`, the rate `E_J≤C_εJ^(2Θ−1+ε)` when `Θ<1`, nor the limit of `log(1+E_(2^n))/log(2^n)`.

The remaining A12 assembly needs A09–A11, a critical-line zeta growth estimate giving a uniform integrable height majorant, and the actual-zero supremum and logarithmic-limit argument. It must fix a zero before taking the lower limit, then take the supremum; it must handle `Θ=1/2` by nonnegativity and `Θ=1` by the elementary endpoint estimate. The relation to the existing displacement carrier also remains part of that final assembly. No rightmost zero or uniform zero-height bound may be assumed.

The exact rate in terms of the **unknown** displacement is independent of the theta-to-prime and tensor constructions. The original proof appendix explicitly makes this separation in its opening paragraph and §§1–7, and the specification README does so in §C. The separate zero-exclusion route is needed for the later specialization to rate zero, represented by C03's dependence on A12 and C01.

## Authorized documentation correction

The review found one misleading dependency phrase in `ENERGY_CONTRACTS.md`: it said that the full A12 exact exponent “requires the theta bridge.” With root authorization, this phrase was replaced by the precise analytic and supremum/limit obligations above, together with the separation from the theta-to-prime/tensor route. This is a documentation-only correction; no mathematical Lean source, fixture, frozen original specification, or source hash changed.

- Contract SHA256 before clarification: `d15684cbaa0e19d467ea8bd6d12504dda9cf14825e87e2e70c7b6b556a2fc5f5`.
- Contract SHA256 after clarification: `030b50d5bb82a2d6a796d7ca9d09658f198e9f703ea6401450821ac517af7be1`.
- No metadata reference to the old contract hash was found under `research/`, `verification/`, or `.github/`; no dependent metadata hash required an update.

No material overstatement was found in the analytic rows of `IMPLEMENTATION_STATUS.json` or the README when read with the explicit fixed-cutoff and cofinal-detector scopes above. Their open A09/A10/A11/A12 boundary and their separation of implementation from proof admission should be retained.
