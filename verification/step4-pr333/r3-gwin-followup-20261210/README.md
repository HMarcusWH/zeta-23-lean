# R3-08 follow-up: actual character bounds and replay infrastructure

This isolated successor of `95054745f3f510d528bde777fab0f15ddb7103bc` preserves
the selected four-root `ResidueClassPrimePower` interface. The concurrent
`PrimePowerProgressions` implementation at
`bd979d45d5fa19747ee43ecaf3194d845619a4f5` remains equivalent alternative evidence;
its qualification receipts are not interchangeable with this lineage's receipts.

## New mathematical ingredient

`FixedModulusCharacterBounds.lean` proves two quantitative bounds for an actual
nonprincipal complex Dirichlet character `chi` of positive modulus `q`:

\[
\left\|\sum_{n=1}^{N}\chi(n)\right\|\le q,
\qquad
\left\|\sum_{n=1}^{N}\chi(n)e^{it\log n}\right\|
\le q\bigl(1+|t|\log N\bigr).
\]

The first allows all natural endpoints, including zero; the second requires
`N >= 1` and allows every real frequency. The exact statements are in
`CharacterBoundsExpected.lean`, independently committed at
`880e0f7027a5b9404e715c8a3359d185e610c841` before the candidate was written.
`PROPOSED_CHARACTER_ROOTS.json` binds the literal expectations and candidate.
There are two declaration roots implementing one mathematical contribution.

The proof cancels complete character periods, bounds the remaining prefix,
applies finite summation by parts, and bounds the variation of the unit complex
phase by a telescoping logarithmic sum. It assumes no character-cancellation
estimate, progression estimate, analytic packet or new axiom. The nonprincipal
character condition is indispensable and is retained explicitly.

This is the ordinary-character estimate used in the small-frequency branch of
Koukoulopoulos's Lemma 2.4, after equation (2.3):
<https://arxiv.org/pdf/1203.0596v3>. It does not supply that lemma's fundamental
sieve input, high-frequency exponential-sum input, or the later higher
logarithmic-derivative and smoothed inversion estimates. `FixedModulusAPVK`
remains an unproved supplier in this follow-up.

For fixed modulus, conductor-dependent constants and strict exceptional-power
terms can be absorbed without a uniform bound as the modulus varies. This does
not remove the frequency-dependent Vinogradov--Korobov problem. The alternative
prime-only route of Thorner--Zaman,
<https://arxiv.org/pdf/2108.10878v2>, retains its zero-free, density and explicit
formula inputs. The previous prime-power correction remains available for that
route but does not establish those inputs.

## Independent provenance proposal

`gamma-provenance/` preserves all original Gamma fixture bytes and validates the
exact published repairs through five ordered transitions across four changed
files. Its additional unchanged fixture is a control. The proposal keeps the
original seven-root scope and every original freeze. It does not change or
bypass the central qualifier's existing `fixture freeze differs` rejection.
See that directory's README for the manifest, exact history and controls.

## Reusable execution procedures

`tools/narrow_cache.py` and `tools/CACHE.md` describe the actual authenticated
official-cache acquisition used to restore the missing Family003 Mathlib cone,
including GaussSum. `tools/fresh_export_replay.py` and `tools/REPLAY.md` describe
fresh project compilation, literal receiving terms and named-export stock-kernel
replay through the unchanged central proof-checking helpers.

These are separate layers:

| Layer | What evidence can establish |
| --- | --- |
| Runtime/member and official cache authentication | Identity of the runtime and dependency bytes used |
| Fresh candidate and fixture compilation | Elaboration of the exact source under that runtime |
| Literal type, binder and axiom checks | Exact statement and permitted logical assumptions |
| Four-channel closure audit | Actual transitive declarations and authenticated origins |
| Named-export stock replay | Kernel acceptance of exported proof terms in an empty environment |
| Recompilation with identical logical paths | Byte reproducibility for those fresh outputs |
| Alternate checker or independent dependency rebuild | Separate gates, never inferred from the preceding rows |

The execution evidence is outside the governed source tree. Consult its manifest
for actual completed, failed and unrun phases; this README is not a qualification
receipt. The portable tool's trivial smoke test is infrastructure evidence, not
an additional mathematical proof.

## Scope boundaries

The classical APVK supplier, the Family003 seven-eighths nonvanishing theorem,
Gamma selectors, and restricted contour bounds remain separate. The Family003
statement requires the complete exception `not (chi = 1 and s = 1)`. It cannot
be substituted for classical APVK or imported through an unchecked dependency.
The receiver-only Family003 scope overlaps one of the six unique targets and
does not create a seventh independent target.

Neither the two new character roots nor APVK alone supply arbitrary-small
S1/S2 tolerance contracts. Existing receiver premises and restricted numerical
ranges are retained. The original frozen 186-unit population, central registries,
policy seals, compiler pins and historical receipts are unchanged. RH, C1 and
Step 4 remain OPEN under their existing admission policy.
