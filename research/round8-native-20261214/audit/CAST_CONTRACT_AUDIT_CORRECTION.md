# Rational-to-real type correction

Root's independently authored exact-source fixture found that the first source
draft's expression `(rawWeight J o e d : Real)` could select the real-valued
polymorphic function and coerce its rational arguments. A green theorem of that
type did not establish the intended rational-to-real value transport.

Every implicit-field cast theorem now forces the inner type, e.g.
`((rawWeight J o e d : Rat) : Real)`. The same correction applies to rawTotal,
rawMoment, repairTotal, repairFirst, repairSecond, and repairedWeight. Functions
with an explicit Q type parameter already force the intended source field.

This changes the theorem's mathematical content to match the independently
intended contract. The original source-001/source-002 green logs must not be used
as evidence for this corrected transport claim. It requires a new compilation
and independent exact-type consumer.
