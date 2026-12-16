# Native regular-band and finite mesh contracts

Frozen from ERH Definition 3.2 and the archived theta bridge Sections 2–5,
before implementation. The rational specialization uses a fixed rational prime
q, fixed delta in (0,1/1000), a=1/2-delta and kappa=delta/1000. At integer u,
m=q^u and X=m^(1/a). The family quantifies over all sufficiently large u;
its interval-count exponent and logarithmic spacing constants are fixed
before u. Both L and its trimmed core and H are actual finite unions of
positive closed intervals. Touching intervals are merged in the canonical
representation. Length, gap, count, support, logarithmic spacing, trim
distance, trim measure, and q^Z fundamental-domain requirements are explicit.

`PrimeExcess` is a separate predicate. It is not a field of regularity or
an input to the eventual geometric lower construction. Its rational weight
is exactly `(p-1)*log(p)/p^2`, and its conclusion holds for every real
dilation s in the same H, with the same trimmed core. The finite prime sum
is cut off only by the actual support upper bound: a theorem must prove
that every eligible prime is inside that finite index range. No arbitrary
numerical truncation is permitted.

These definitions and their geometric/arithmetic consequences do not assert
the existence of any regular family with prime excess. The fixed-zero
witness, explicit formula, probability construction and all-dilation
argument remain separate suppliers.

## Explicit rational mesh predecessors

For all positive natural D and all natural k, use the literal rational node

`v(D,k) = ((D+1)*(D+k)) / (D*(D+k+1))`.

Prove its offset `v(D,k)=1+k/(D*(D+k+1))`, its initial value, its exact
increment `(D+1)/(D*(D+k+1)*(D+k+2))`, and strict monotonicity at each
successor. These algebraic results do not alone prove the asymptotic cell
count, the rounded crossing index, lift support or trim regularity.

For endpoint separation, finite rational arithmetic must prove a nonzero
cross difference for distinct primes p,p' and endpoints a/b,c/d with
positive denominators, using primality and the failure of p to divide a or
d. This argument also applies when the two endpoints coincide. The spacing
bound is at least 1/(b*d); denominator bounds then yield the printed
m^(-12). No generic separation oracle is allowed to replace that arithmetic.
