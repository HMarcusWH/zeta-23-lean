# Native Round 8 continuation

This continuation builds the complete repaired-source analytic core and concrete
tensor algebra on the exact sealed foundation
`96555f1f47974e1844dbc74b44d289c1f386f297`. It also defines the actual rational
regular-band interface and proves finite mesh and endpoint arithmetic.

**This is not the completed native RH proof.** The uniform analytic upper
estimate, the theta-to-prime construction, and the common tensor functionals
and comparison bounds still require native suppliers. The original 69-package
specification is preserved verbatim. `IMPLEMENTATION_STATUS.json` records the
new implementation separately from historical package status and admission.

## Exact analytic results now implemented

The physical source is the unchanged repaired Möbius prefix, with fixed odd/even
tails and the two original repair intervals. For every positive even natural
`J` and every real parameter pair `(o,e)`, the new code proves the following.

1. The actual residual is integrable on its complete period and has continuous
   mean zero. Its prefix vanishes on `[1,J+1)`, and its existing boundedness,
   periodicity and unit-cell identities remain tied to the original source.
2. The complete positive-index energy is summable and equals the full real
   half-line integral:

   ```text
   E_J = sum_{k>=1} R_J(k)^2 / (k*(k+1))
       = integral_{1}^{infinity} R_J(x)^2 / x^2 dx.
   ```

   Every signed cross term between two actual sources has a separately proved
   absolutely summable series and complete integral identity. Energy is strictly
   positive, with a witness from the actual common period.
3. The actual finite Dirichlet polynomial is

   ```text
   W_J(s) = sum_{d in sourceSupport J} (real repaired weight at d) * d^(-s).
   ```

   Its coefficients are explicitly cast from the real source into the complex
   field. On `Re(s)>0`, away from 1, the complete residual Mellin transform is
   `(1 - zeta(s)*W_J(s))/s`. The punctured limit of `zeta(s)*W_J(s)` at 1 is
   `W'_J(1)`. No totalized pole value is substituted for that limit.
4. The full-frequency Plancherel identity is

   ```text
   E_J = 1/(2*pi) * integral_{t in R}
     |1-zeta(1/2+it)*W_J(1/2+it)|^2 / (1/4+t^2) dt.
   ```

   The actual log-residual has proved L1 and L2 membership; the frequency
   integrand is integrable on the entire real line. The normalization is checked
   independently from the source proof.
5. Every hypothetical actual zeta zero `rho`, with `1/2 < Re(rho) < 1`, forces

   ```text
   E_J >= (2*Re(rho)-1)/norm(rho)^2 * (J+1)^(2*Re(rho)-1).
   ```

   The coefficient is positive and the dyadic energies tend to infinity for
   every fixed parameter pair. The proof uses the actual zeta equation, the
   proved Mellin transform, exact prefix cancellation, and weighted
   Cauchy–Schwarz. It does not assume the lower bound or the transform.
6. The elementary upper estimate is

   ```text
   E_J <= residualBound(J,o,e)^2/(J+1)
       <= (2*coefficientCap(o,e)+1)^2 * J.
   ```

   This is a coarse linear estimate. It does not imply the desired subpower
   estimate or determine the zero displacement.

The complex finite odd/even Möbius Dirichlet recurrences now hold at every
natural cutoff, including zero. Their halving expansion retains natural
division `N/2^j`; the complete indexed sum has explicitly proved finite support
and summability. These results complete the previously missing complex portion
of the A02 contract.

The main mathematical targets of A04–A08, including the cofinal A08 receiver,
are present as native proofs. Formal package admission remains separate from
these implemented theorem contracts. See `ENERGY_CONTRACTS.md`,
`ENERGY_AUDIT.md`, and `ENERGY_EXTRACTION_PROVENANCE.json` for exact statements,
source provenance, and the first remaining analytic suppliers.

## Concrete tensor algebra and ordered windows

The coefficient array and its basis alphabet are distinct types. Local
restriction is an actual finite contraction by matrices, with proved identity,
composition, coefficient change, tensor-product compatibility, and block-sum
compatibility. Grouping coincident indices uses an exact assignment equivalence.
Shared labels are literal diagonal arrays; coefficient changes preserve their
label alphabet. Explicit alphabet bijections prove the array associativity,
commutativity, unit, zero, and distributivity laws used by the tensor semiring.

The fixed-site quotient by mutual actual restriction now carries a constructed
commutative semiring. Quotient equality is precisely the pair of witnessed
restriction relations; addition and multiplication descend from the array laws.
Its zero is characterized by the zero coefficient array when the site set is
nonempty, and zero differs from one over a nontrivial coefficient semiring.
The geometric placement field is not part of this fixed-site carrier. Varying
finite supports, padding, and arbitrary contractions on whole coincident grouped
spaces still require explicit compatible quotient maps.

The bit-polynomial identities now quantify every order and every commutative
coefficient ring. They include the exact complementary identity, zero/one
factorization, and idempotent flatness. The Dwork finite algebra includes every
exponent in the slope inequality and exact Frobenius/row-translation identities.
These are algebraic suppliers, not a proof of the full local pressure bound.

The ordered window closure consists of actual integral polarized series,
Newton coefficient stabilization, fast/slow factorization, signed slope support,
explicit matrix masks, and marked-slot insertion formulas. The new native
consequences prove ordered refinement and cancellation of every slot outside
its half-open slope window. Input-letter commutation is explicit; cut matrices
are not assumed to commute. No abstract window criterion or external terminal
is used as a supplier.

The window source port is pinned to
`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, with original source
blobs, hashes, Apache-2.0 attribution, compatibility changes, and the exact
excluded template APIs retained in `UPSTREAM_WINDOWS.json` and the adjacent
source archive. Its host compilation uses the repository's unchanged Lean and
Mathlib pins. It is not a port of the external RH endpoint or its different
scale convention.

T33 still requires the actual operator-model correspondence and complete
bit/window construction with the quantitative bounds required downstream. The
commutative bit identities and the ordered matrix window identities are not
silently identified with each other. The geometric spectrum, modular plane,
adelic height, common functional and residue functional are separate unfinished
mathematical obligations.

## Actual rational bands and finite arithmetic

`RegularData.lean` specializes the printed regular-data definition to the
rational case. The fixed prime and delta precede every scale and band. The
same fixed regularity constants govern all sufficiently large natural scales.
The multiplicity and horizon scales tend to infinity and satisfy the exact
printed power relation.

Bands are actual finite unions of separated positive closed intervals.
Regularity states the support, length, gap, interval-count, logarithmic spacing,
fundamental-domain, trim-distance and trim-measure requirements. A positive
scale forces the dilation band to be nonempty.

`PrimeExcess` is a separate predicate uniform over every real dilation in the
same band. Its weight is exactly `(p-1)*log(p)/p^2`. The support-derived finite
sum equals the convergent all-prime sum and is independent of the chosen upper
support bound. No finite numerical cutoff stands in for the intended sum.

`MeshArithmetic.lean` proves the actual rational node formula, exact increment,
and monotonicity. `EndpointSeparation.lean` proves the nonzero prime cross
numerator, the rational spacing bound, and the resulting at-most-one-prime
endpoint exception under explicit denominator/nondivisibility bounds. The same
argument includes coincident endpoints. The complete lifted mesh, its height
bounds and the uniform probabilistic construction are still required.

The independent `REGULAR_DATA_AUDIT.md` compares the literal geometry to the
archived ERH Definition 3.2. It does not assert the existence of prime-excess
bands or certify the full theta bridge.

## Exact preservation and verification

The original eight modules, four consumers, all 44 registered roots, original
registry, source seal, uploaded specification, and prior evidence are immutable
predecessors. The new continuation registry appends its independently authored
consumers and roots. The new source authority allows only the reviewed additive
paths plus the three deterministic dispatcher/classification postimages.

The dedicated workflow is `step4-round8-native-continuation.yml`; the driver
and executable instructions are under
`verification/round8-native-continuation-20261214/`. The evidence directory
records runtime authentication, exact dependency Git identities, fresh native
compilation, independent expected types, axiom reports and semantic controls.

The recorded combined local run passed all 32 modules and 15 independent
expected-statement consumers, including all 185 registered axiom roots. All nine
semantic negative controls failed at their intended theorem application, and the
paired correct window control compiled. The run used a fresh private native
object directory, the authenticated host runtime, and exact dependency source
pins with cached dependency objects. Its source mode is explicitly
`HASH_BOUND_LOCAL_SOURCE_ONLY`; an exact published-commit replay is a separate
post-publication check. See `evidence/combined-local/result.json` and the archive
map for command exits, source hashes and retained probe sources.

The continuation profile reports `LOCAL_OR_CI_NATIVE_CONTINUATION_ONLY`.
Dependency objects may be cached. This is not two clean dependency rebuilds,
alternate-kernel replay, a complete four-channel declaration-origin audit,
source-epoch admission, canonical Step 4 closure, or proof of RH. Skipped,
queued, timed-out, failed or missing execution is never a pass.

## First unresolved proof obligations

- **A09/A10:** a normalized holomorphic-log/three-circles reciprocal-zeta estimate
  with every positive height loss, then the actual sharp half-integer Möbius
  Perron cutoff with uniform truncation error and both horizontal edges. Existing
  smoothed Perron and fixed-loss estimates do not supply these statements.
- **A13–A18:** actual CRT covariance and cofactor arithmetic, all-scale squarefree
  counts, the two-sided Gram bound, and the resulting compression statements.
  The earlier algebraic receivers retain their arithmetic premises.
- **P01–P10:** the actual theta density transform and trace, multiplicity-aware
  density division, explicit formula, complete rational lift/trim construction,
  and a single domain working for all dilations. Fixed numerical scale identities
  and band definitions do not prove this construction.
- **T01 geometry:** compatible changes of finite support and grouping at actual
  placements, including arbitrary local maps on a whole grouped tensor space.
  The constructed fixed-site quotient supplies only its algebraic predecessor.
- **T02–T19:** the spectrum/comparison and geometric suppliers, modular plane,
  adelic height, and one common global functional with its associated residue
  functional. An asserted law record cannot discharge their existence.
- **T20–T36:** actual admissibility and universal tag soundness, local pressure,
  arithmetic upper bound and geometric lower construction on the same data and
  functionals. The verified finite identities are predecessors of these results.
- **C01–C04:** the final contradiction and its RH/energy/compression consequences
  remain unimplemented because their mathematical suppliers remain open.

No terminal theorem or historical claim status is promoted by this continuation.
