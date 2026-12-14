# A01–A04 intended contracts, frozen before proof bodies

These targets were specified in a tool call and sent to root before Source.lean
was written on 2026-12-14. This copy restores those same contracts after an
executor recovery removed the original note. It is not a completion receipt.
Namespace: `Zeta23.Step4Compression.Native.ExactPrefixEnergy`.

## Literal definitions

`sourceSupport J = Finset.Ioc 0 (2*J)`;
`firstBlock J = Finset.Ioc J (J + J/2)`;
`secondBlock J = Finset.Ioc (J + J/2) (2*J)`.
The middle endpoint equals floor(3J/2). Equal block cardinalities require even J.

The field-polymorphic `rawWeight J o e d` is zero at d=0 and d>2J, actual
`ArithmeticFunction.moebius d` on 1<=d<=J, o*mu(d) on the odd tail and e*mu(d)
on the even tail. Q and R instantiate the same definition.

`rawTotal` and `rawMoment` sum actual raw weights on `sourceSupport`, respectively
without weight and divided by d. `harmonicFirst`, `harmonicSecond` sum 1/d on
the actual blocks. D=`repairGap` is their difference. S=`repairTotal` is
`-2*(rawTotal+2)/J`; a=`repairFirst` is `(-rawMoment-HB*S)/D`;
b=`repairSecond` is `(HA*S+rawMoment)/D`. `repairedWeight` adds exactly a on
the first block and b on the second block, remaining unchanged elsewhere.

`residual J o e x = 1 - sum_{d in sourceSupport J}
  repairedWeight J o e d * (Int.floor (x/d) : R)`.

## A01 exact source targets

```lean
rawWeight_zero (J : Nat) (o e : K) : rawWeight J o e 0 = 0
rawWeight_prefix (J d : Nat) (o e : K) (hd : 0 < d) (hdJ : d <= J) :
  rawWeight J o e d = (ArithmeticFunction.moebius d : K)
rawWeight_odd_tail (J d : Nat) (o e : K) (hJd : J < d)
    (hdJ : d <= 2*J) (hodd : Odd d) :
  rawWeight J o e d = o * (ArithmeticFunction.moebius d : K)
rawWeight_even_tail (J d : Nat) (o e : K) (hJd : J < d)
    (hdJ : d <= 2*J) (heven : Even d) :
  rawWeight J o e d = e * (ArithmeticFunction.moebius d : K)
rawWeight_outside (J d : Nat) (o e : K) (hd : 2*J < d) :
  rawWeight J o e d = 0
rawWeight_ratCast (J d : Nat) (o e : Rat) :
  (rawWeight J o e d : Real) = rawWeight J (o : Real) (e : Real) d
repairedWeight_ratCast (J d : Nat) (o e : Rat) :
  (repairedWeight J o e d : Real) = repairedWeight J (o : Real) (e : Real) d
```

Also `repairedWeight_prefix` and `repairedWeight_outside` with the same guards.
K has a Field instance. Independent rational fixtures must freeze the three basis
parameters (0,0), (1,0), (0,1), and the frozen (7/16,25/32) rule.

## A02 parity targets

Define actual positive-index `mertens`, `reciprocalMertens`, and the odd restriction
`oddReciprocalMertens`. For every natural J, including zero, and every real o,e:

```lean
rawTotal_eq_parity_formula :
  rawTotal J o e = (1-e)*mertens J + o*mertens (2*J)
rawMoment_eq_parity_formula :
  rawMoment J o e = (1-e)*reciprocalMertens J +
    o*reciprocalMertens (2*J) + (e-o)*oddReciprocalMertens J/2
```

Finite fixtures or generic partition identities alone do not complete A02.

## A03 actual repair targets

For `hJ : 0 < J` and `heven : Even J`, prove actual block cardinalities J/2 and:

```lean
one_twelfth_le_repairGap : (1/12 : Real) <= repairGap Real J
repaired_sum_eq_neg_two :
  (sum d in sourceSupport J, repairedWeight J o e d) = -2
repaired_moment_eq_zero :
  (sum d in sourceSupport J, repairedWeight J o e d / (d : Real)) = 0
```

Also uniqueness among the two actual block constants. Generic 2x2 algebra with
a supplied nonzero determinant is only an auxiliary. Full A03 also requires the
declared uniform coefficient cap, including 49 for each basis source.

## A04 actual residual targets

With `0 < J` and `Even J`, prove:

```lean
residual_prefix (hx : 1 <= x) (hxJ : x < (J : Real)+1) : residual J o e x = 0
residual_eq_fract (x : Real) :
  residual J o e x = 1 + sum d in sourceSupport J,
    repairedWeight J o e d * Int.fract (x/(d : Real))
residual_abs_le (x : Real) :
  abs (residual J o e x) <=
    1 + sum d in sourceSupport J, abs (repairedWeight J o e d)
```

Additionally prove a positive actual common integer period and its zero mean.
Using `(2*J)!` is a legitimate explicitly stated common period refinement;
periodicity must be proved for the unchanged actual residual. Full A04 remains
partial until all prefix, boundedness, periodicity and zero-mean claims are proved.

## Qualification boundary

No sorry, admit, custom axiom, imported terminal, or hypothetical Möbius
cancellation bound. Independent exact-type consumers and standard-axiom audits
must precede compiler-verified status. A01–A04 do not prove RH or A05–A18.
