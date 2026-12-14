# R3-02 follow-up: affordable determinant certificate for the actual physical quotient

**10 December 2026 — isolated research handback; no scientific admission.**

## 1. Outcome and correction to the preceding handback

The follow-up derives an **affordable retained-input determinant certificate for the actual physical quotient**, on the original selected family and rational scale. It uses the complete marked-operator type estimate already present in the arithmetic source, followed by the actual ramified pullback and physical-integrality bridge. The selected charge is

\[
\boxed{\delta_t=|t|\,\dim_{\mathbb C}(\mathrm{Column})\,\mathrm{budget}
\le 5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget}.}
\]

This is the direct determinant alternative requested in the follow-up. It does not depend on a rowwise diagonal construction or a rank-to-affordability inference. At a fixed place, the local certificate can be chosen to clear every permitted multifold twist simultaneously. The actual physical lift and actual coordinate map preserve that same coefficient matrix and its determinant.

The decisive accounting fact is `allowedLoss(p) = 3*loss(p)` at a nonsplit prime. The retained global theorem `sum_allowedLoss_mul_log_le` already includes this factor three and the separate level-prime charge. Therefore the full marked endpoint fits the budget after physical transport. The preceding R3-02 handback was too restrictive in leaving retained-input affordability dependent on a further surviving-layer estimate. This follow-up corrects that interpretation. The older evidence remains preserved with its original date and disposition.

The broad hybrid index conclusion already exists in source through `hybrid_short_index` and `exists_indexDvd_Bmu_divisible`. The new work exposes its lower-level marked quotient certificate, authenticates the physical/coordinate transport, and strengthens the local matrix quantifier to all permitted twists at once. It is **not a new independent proof of the B051/B052 arithmetic**, an optimal determinant computation, or a measured physical depth profile.

The complete argument is a paper derivation from the explicitly retained arithmetic and R2 physical bridge. Seven Lean candidate declarations implement it and the lift/rank adapters. All seven remain **CANDIDATE_UNCOMPILED**. No fixture, candidate, exact-type, closure, fresh-kernel, repeat, independent-rebuild or alternate-checker pass is claimed. Thus the follow-up's mathematical alternative has been supplied at the retained-input paper/source level; its formal qualification gate has not been met.

## 2. Source identity, scope and provenance

| Item | Exact identity |
|---|---|
| Repository | `HMarcusWH/zeta-23-lean` |
| Assigned Round 3 base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Previous R3-02 delivery / follow-up base | `44964256cab43caaa705f900a0ddccfbbb4cb162` |
| Isolated branch | `research/step4-r3-b051-b052-followup-20261210` |
| Independent fixture freeze | `2e26ddff801870ba36966f375a496456e6d1a59f` |
| Candidate source commit | `80b8ff29de20936680e51607e7816faeb2346f43` |
| Final follow-up head | `b7d1328b18219cebccea03e43eaa1905be78902b` |
| Final tree | `665adc6e09096d56bbc0cae7a59b5aff9e024ffc` |
| Incremental comparison | `git diff 44964256cab43caaa705f900a0ddccfbbb4cb162 b7d1328b18219cebccea03e43eaa1905be78902b` |
| Delta | Eight additions: three candidate modules, three literal fixtures, one proposed map, one README |
| Original units owned / discharged | `0 / 0` |
| Original denominator | 186 units, 136 frozen expectations, five original registries; unchanged |

The three expectation files were committed before any of the three candidate modules. The follow-up preserves all previously tracked files. No peer candidate was copied into the active source as an already qualified theorem. No main/PR333 push, merge, source-seal or registry change, broad shared build, or duplicate CI dispatch was performed.

The incremental patch applies to the previous R3-02 delivery. The evidence archive also includes a cumulative patch and a Git bundle from the assigned `9f62bf89...` base, preserving the prior and follow-up fixture ancestry. A clean-index replay verifies the resulting tree; that is an artifact-integrity check, not a Lean proof check.

## 3. Authenticate the actual lift and actual coordinates

Write \(P_s=\mathrm{projectedPoincare}(s)\). Its literal source definition is the composite of the chosen seesaw inclusion, Poincare map, and actual good projection/translate. The original scaling inside `scaledInclusion` and the `Nat.card D.G` factor in the good projection remain present.

The physical map is

\[
\Theta_\vartheta=\mathrm{iotaAtLevel}(\vartheta)\circ\mathrm{rows.subtype}.
\]

The retained `iotaAtLevel_injective` applies to every actual multifold twist. It follows that every \(\Theta_\vartheta\) is injective. The actual physical carrier and range-restricted lift are

\[
W=\operatorname{range}\Theta_1,\qquad
L=\mathrm{m47LiftMap}=(\Theta_1).\mathrm{rangeRestrict}.
\]

Thus \(L\) is injective, and inclusion \(j:W\hookrightarrow\mathrm{LevelForm}_1\) satisfies \(jL=\Theta_1\). The M35 physical objects are aliases of these exact M47 objects. This authenticates the map used by the physical block construction.

For an actual finite translate family, keep the genuine joint map

\[
F(\phi)=\sum_i qP_{s_i}(\phi_i).
\]

The candidate proves

\[
\ker(LF)=\ker F,\qquad
\ker(\Theta_\vartheta F)=\ker F,\qquad
\dim\operatorname{range}(\Theta_\vartheta F)
=\dim\operatorname{range}F.
\]

These statements retain cross-translate cancellation. They also cover an empty family, repeated translates, and zero q. They do not assert injectivity of the projected Poincare map or of the joint map F.

For a supplied orthonormal basis \(b\) of the actual physical carrier, set

\[
e_b=\mathrm{m47LiftEquiv}\mathbin{\mathrm{trans}}\mathrm{m43Coord}(b).
\]

This is the exact coordinate equivalence used in the block construction when specialized to its basis. At a place \(\iota\) and twist \(\vartheta\), define

\[
N_{\iota,\vartheta}=\Theta_\vartheta^{-1}(\mathrm{integralForms}(\iota)),
\qquad
N^c_{\iota,\vartheta}
=(\Theta_\vartheta\circ e_b^{-1})^{-1}(\mathrm{integralForms}(\iota)).
\]

The coordinate target is exactly \(e_b(N_{\iota,\vartheta})\). Consequently

\[
(e_bF)^{-1}(N^c_{\iota,\vartheta})=F^{-1}(N_{\iota,\vartheta}),
\qquad
\mathrm{rows}/N_{\iota,\vartheta}
\simeq_O\mathbb C^{\mathrm{rowDim}}/N^c_{\iota,\vartheta}.
\]

Here \(O\) is the original embedding valuation ring. Restriction gives the corresponding equivalence of the physical image quotients. The coordinate theorem does not assert surjectivity onto the quotient of the entire ambient level-form space.

For every coefficient matrix U over O and every actual caller family,

\[
\Theta_\vartheta\!\left(\sum_kU_{ik}F(x_k)\right)\in\mathrm{integralForms}(\iota)
\iff
\sum_kU_{ik}e_b(F(x_k))\in N^c_{\iota,\vartheta}.
\]

The matrix U is identical on both sides. Its determinant, divisibility and local price are unchanged. The candidate also proves the corresponding `IndexDvd` equivalence for all finite families.

Orthonormality does not identify \(N^c\) with the standard lattice \(O^{\mathrm{rowDim}}\). Nor does a distinguished-complex-place coordinate norm identity prove S34's all-embedding `normSqAt` or covolume bounds for arbitrarily embedded coordinates. Those bounds remain attached to the original physical forms, reconstructed identically by the coordinate inverse. This avoids an unproved coordinate-integrality or metric assertion.

## 4. Actual physical quotient and its affordable determinant

Fix an admissible datum D, a nonsplit prime p, an actual place \(\iota\), a full mark \(\Lambda\), and the existing rational q with its retained valuation at p. Put

\[
\begin{aligned}
A&=\mathrm{integralColumns},&
Y&=\left(\prod_{\lambda\in\Lambda}\mathrm{markOperator}(\lambda)\right)^m,\\
j_p&=\mathrm{jetCeil}(p),&
S&=Y(A)+p^{j_p}A,\\
u&:\mathrm{ramifiedColumns}\longrightarrow\mathrm{Column},&
M&=u^{-1}(A),\quad K=u^{-1}(S),\\
f_s&=(qP_s)|_O,&
N_{\mathrm{all}}&=\bigcap_{\vartheta:\,p\perp\mathrm{levelNorm}(\vartheta)}
\Theta_\vartheta^{-1}(\mathrm{integralForms}(\iota)).
\end{aligned}
\]

The exact retained theorem `Data.IsMarked.hasType_prod_markOperator_pow` contains both preservation \(Y(A)\subseteq A\) and the determinant witness

\[
\exists\ell\in\mathbb N,\quad
\ell\le3\,\mathrm{loss}(p)\,\dim_{\mathbb C}\mathrm{Column},
\qquad \operatorname{IndexDvd}(A,S,p^\ell).
\]

The definition of `HasType` contains this `IndexDvd` assertion; the argument does not infer a determinant estimate from an informal scalar average. `IndexDvd(M,N,z)` means that every finite family in M admits a square O-matrix with determinant dividing z whose recombined rows lie in N. It requires no DVR, Smith normal form, finite-free quotient or identification of p as a uniformizer.

The retained R2 physical bridge `m48_marked_physical_integral` gives

\[
K\subseteq f_s^{-1}(N_{\mathrm{all}})\quad\text{for every }s.
\]

Pulling the complete source index through the literal inclusion u with `IndexDvd.comap` therefore gives

\[
\operatorname{IndexDvd}(M,f_s^{-1}(N_{\mathrm{all}}),p^\ell)
\quad\text{for every }s.
\]

The same \(\ell\) works for all translates. No preservation of the ramified range by Y is assumed. The comap is taken of the complete sum S; it is not split into an unjustified sum of ramified intersections.

For a finite translate set t, define the actual source-image module

\[
H_t=\operatorname{span}_O\left(N_{\mathrm{all}}
\cup\{f_s(\phi):s\in t,\ \phi\in M\}\right).
\]

`IndexDvd.sup` now supplies the quantitative statement about the actual surviving quotient \(H_t/N_{\mathrm{all}}\):

\[
\boxed{\operatorname{IndexDvd}(H_t,N_{\mathrm{all}},p^{\ell|t|}),\qquad
\ell\le\mathrm{allowedLoss}(p)\dim_{\mathbb C}\mathrm{Column}.}
\]

For every eligible caller family \(y_1,\dots,y_n\) from the all-place integral ramified source, evaluating this assertion produces an actual coefficient matrix B with

\[
\boxed{\det B\mid p^{\ell|t|},\qquad
\Theta_\vartheta\left(\sum_kB_{ik}y_k\right)\in\mathrm{integralForms}(\iota)
\quad\text{for all permitted }\vartheta\text{ and all }i.}
\]

This is an existential arithmetic determinant certificate; no numerical matrix entries were calculated. Empty, repeated and dependent caller families remain in its literal statement. At fixed p and place, \(\ell\) is chosen before translates and the caller family; B is chosen after that family but before every permitted twist. The result is stronger than the twist-by-twist matrix quantifier required by `IndexLe` on this marked branch.

## 5. What the operator, ramified and cross-translate investigations establish

The actual marked operator is the p-power-normalized local split Hecke operator. Its type theorem uses the actual coordinate intertwining `hY` in `TwistedHeckeType`. That identity relates the coordinate twisted-Hecke operator to the marked column operator. It does not itself identify either operator with a physical-row endomorphism.

The physical connection is the R2 bridge. For a ramified column in S, it uses the marked Bmu gauge on the Y(A) summand and the jet-clearing Bmu gauge on the \(p^{j_p}A\) summand, and then the actual seesaw and good-projector integrality. The two summands need not separately be ramified. The seesaw is applied to their ramified sum. At a nonsplit prime, the scale conversion is exact:

\[
\beta=\lceil\mathrm{gain}(p)-3\mathrm{loss}(p)\rceil,
\qquad
\mathrm{retainedScaleExponent}(p)
=\lfloor3\mathrm{loss}(p)-\mathrm{gain}(p)\rfloor=-\beta.
\]

The marked gauge exponent is \(2\mathrm{loss}-\mathrm{gain}\); the jet summand has exponent \(\mathrm{loss}-\mathrm{gain}\). The source's actual lower bound on loss supplies the required rounding slack. Both B052 end factors \(w^S\), with \(w^2=p\), remain in the retained theorem; their combined factor is \(p^S\). Neither their paired cost nor the excess condition is removed.

For an individual translate, the extra physical denominator preimage is \(C_s=f_s^{-1}(N_{\mathrm{all}})\), containing \(K+\ker f_s\). For a translate family, the genuine joint map is \(F_t((\phi_s))=\sum_sf_s(\phi_s)\). Its kernel retains cross-translate cancellations; no product of separate kernels is substituted. The determinant argument bounds the actual image quotient and permits all these additional relations.

The inspected ramifying operator is a product of central differences, and `ramifiedColumns` is its range. No integral retraction or integral direct-sum splitting is supplied. The good projector has actual reflection-sum annihilation relations, but no inspected source quantitatively matches those killed directions to every expensive marked-depth direction at the served prime. Accordingly, **this delivery does not claim that the additional physical kernel eliminates all expensive directions**.

The source-specific result is the affordable aggregate determinant bound above. Additional kernel cancellation can lower the true optimum, but no such improvement is needed for the retained cap. A bound on successive generator counts, an exact minimum physical depth, and a quantitative annihilation profile remain open here. The determinant certificate is not converted into an integer-layer mass identity over the actual nondiscrete valuation ring.

## 6. Charges fixed before every required place and twist

For a fixed original selected prefix w, let \(C=\dim_{\mathbb C}\mathrm{Column}\). Define the prime charge before local choices by

\[
e_w(p)=
\begin{cases}
0,&p\text{ is in the established unmarked class},\\
|w.t|\,C\,\mathrm{allowedLoss}(p)\log p,&\text{otherwise}.
\end{cases}
\]

For each fixed p and every place, the local determinant bound implies

\[
\|\iota_p(\det B)\|\ge p^{-\ell|w.t|}
\ge\exp(-e_w(p)).
\]

The natural exponent \(\ell\), full mark and matrix may depend on the place. Their common real upper price does not. This is the quantifier order in `Data.IndexLe`. A single integer row-depth assignment valid at every place is a stronger rowwise interface; it is not silently required or asserted for this determinant route.

All prime branches are accounted for. An exceptional nonsplit prime is served, so a full mark exists at each place, and the hybrid scale equals the retained scale there. The established unmarked branch has determinant one. At the level prime N, `m48_level_projected_index` uses the retained Fourier preimage and its gauge, paying the level charge once. At the remaining primes, the unit-scale integral-family branch has determinant one.

The retained definition is

\[
\mathrm{allowedLoss}(p)=
\begin{cases}
3\mathrm{loss}(p),&p\in\mathrm{nonsplitPrimes},\\
4mfb,&p=N,\\
0,&\text{otherwise}.
\end{cases}
\]

The level prime is not nonsplit. For every finite set U, the actual source theorem gives

\[
\sum_{p\in U}\mathrm{allowedLoss}(p)\log p\le\mathrm{budget}.
\]

Therefore

\[
\sum_{p\in U}e_w(p)\le |w.t|C\,\mathrm{budget}=\delta_w.
\]

Multiplying the literal `w.count` inequality by the nonnegative budget yields the original selected cap. No division by row dimension or new positivity premise is used. The result supplies both `D.IndexLe w.y δw` and the cap inequality on exactly the original q, t and rows. The selected prefix's linear independence, near-spanning property and all-embedding covolume bound remain attached to those same rows.

The exact receiving call is `m48_exact_short_of_selected_index D w h.1 h.2`, where h is the new selected-index conclusion. It is a retained-input application of the existing `ExactShort` receiver. No original supplier contract is discharged or weakened by this composition.

## 7. Served pair: quantitative price, no invented Data instance

For `d=9239`, `p=535919`, the source supplies explicit `m48ServedParameters` and proves the served-prime facts for **an arbitrary `D : Data m48ServedParameters`**. The pair does not choose D.

The inspected `Data` requires real scales, very large integer parameters and power constraints, a finite thick set, two auxiliary primes, an algebraic integer with a norm relation, and a prime-window existence witness, together with all admissibility proofs. The later definitions choose additional levels, field embeddings, branching data, seesaw maps and bases. `DataExist` supplies eventual abstract existence, not an enumerated certified finite coordinate fixture for these particular parameters.

No fully materialized admissible D, exact selected q/t/row family, or finite model of the local maps and integral modules was found. Consequently no actual surviving depth profile, shallow-rank function, invariant factors, or minimizing determinant was computed. Choosing an abstract object classically does not provide executable coordinates for this computation.

A uniform source-specific price identity is nevertheless available. `IsServed p` includes `not IsShortPrime p`, so with \(L=\mathrm{logB}\),

\[
\mathrm{loss}(p)=\frac{faL^2}{p},\qquad
\mathrm{budget}=faL^3.
\]

Thus the new candidate proves the exact identity

\[
\boxed{\mathrm{allowedLoss}(535919)\log535919
=\frac{3\log535919}{535919\,L}\,\mathrm{budget}.}
\]

At the existing \(L\ge64\) bound, the coefficient is at most

\[
1.15383618279099778377247072729878597475855689307122\times10^{-6}
<1.154\times10^{-6}.
\]

Multiplication by \(|t|C\) gives the served-prime upper contribution to the physical family certificate. This is approximately 0.0001154 percent of \(\delta_t\), not a measured fraction of surviving directions or a global sum over only one prime.

The evidence contains both an 80-digit Decimal calculation and an exact rational diagnostic. The latter verifies

\[
\sum_{k=0}^{40}\frac{(1649/125)^k}{k!}>535919,
\qquad
\frac{3(1649/125)}{64\cdot535919}
=\frac{4947}{4287352000}<\frac{577}{500000000}.
\]

The positive exponential series implies \(\log535919<1649/125\), proving the advertised decimal upper bound on paper. Normal Python and `python -O` both exited zero with identical outputs and diagnostic hashes. The script uses explicit error checks that remain active under optimization. These are arithmetic diagnostic receipts, not Lean proof receipts or a physical profile. No prior primality or uniform full-row clearing obstruction was rerun.

## 8. Proposed peer interfaces and exact consumption

| Peer | Delivered source head | Treatment in this follow-up |
|---|---|---|
| R3-01 / S3 | `1c8600954b9caafc8dd8864cf4609f6249a87ad5` | Actual-map rank lower bound and positive rank are explicit premises of the coordinate-rank adapter. They are not used to infer valuation affordability. |
| R3-04 / S4 | `c43b7e9c418659d820be0f735a0bbabd0981698d` | The translate-invariant preimage proposal is compatible with the same actual source and target. The joint sum map retains cancellations; equality of individual preimages does not remove the finite-translate factor. No unqualified peer source is imported. |
| R3-03 / S34+ | `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a` | The original selected-family receiver can consume the direct `IndexLe` certificate. Its rowwise combined cost/rank criterion remains an alternative for obtaining extra savings or an independent estimate. No actual two-tier or multilevel physical depth profile is claimed. |

The R3-01 literal rank coefficient is \((1-5001/(1000b^4))\dim\mathrm{Column}\). The coordinate adapter transports it through nonzero q, the actual lift and the supplied actual basis, producing a nonzero complex matrix entry. No bounded local valuation follows from that nonzero entry.

The R3-03 Lean proposal supplies a two-tier sufficient criterion with costs uniform before places/twists and cap `L_N + r*tau + (R-r)*H`. Its fuller rank-truncated multilevel formula is a paper result. These rowwise mechanisms do not describe the optimum over arbitrary non-diagonal determinant matrices. The new direct endpoint avoids having to establish their rowwise premises for this retained-input route while preserving the original family and budget.

Twenty peer root signatures and fifteen delivered Lean source/fixture snapshots are preserved with exact Git blobs and SHA-256 hashes. The peer new roots remain uncompiled. Narrow S3 reports about an existing fixture and unchanged M42 support are preserved as donor evidence; they do not qualify its three new roots or this follow-up. Retrospective S34+ fixture serializations are labelled as retrospective.

## 9. New candidate declarations and qualification

| Proposed ID | Declaration | Role |
|---|---|---|
| R3-02.F01 | `Data.m48_actual_lift_family` | Actual lift, injectivity, and joint kernel/rank transport |
| R3-02.F02 | `Data.m48_actual_coordinate_target` | Exact coordinate target, quotient equivalence and same-matrix index transport |
| R3-02.F03 | `Data.m48_actual_coordinate_rank` | Conditional actual-rank transport and indexed nonzero coordinate |
| R3-02.F04 | `Data.m48_marked_physical_quotient_index` | Full marked endpoint transferred to the actual physical quotient |
| R3-02.F05 | `Data.m48_marked_physical_family_matrix` | Universal finite-family determinant certificate, simultaneous in permitted twists |
| R3-02.F06 | `Continuation.m48_selected_marked_quotient_index` | All-place selected charge within the original cap |
| R3-02.F07 | `Continuation.m48_served_marked_cost_ratio` | Exact served certificate price identity |

In the last two rows, `Continuation` abbreviates `Zeta23Arithmetic.Research.Step4Compression.Continuation`. Every declaration has a pre-body frozen literal expectation and status **CANDIDATE_UNCOMPILED**. Source-header comparisons reported equality after whitespace normalization; these are not elaborated type, universe or binder comparisons.

The fresh runtime inventory identified Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and the compatible Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. Newly available cache inputs resolve the old 1,202-module generic Mathlib import cone. However, the actual project parent objects remain absent, including `M48PhysicalIndexTransfer`, `LocalStatement`, `ModuleIndex`, `M48SelectedPrefix`, `M48HybridNormalization` and `ShortAndEnough`.

The unchanged compact preparation also retains its historical source-blob blocker `6f6e94f609b11dbe508bbcbc0c6231bebb87e674`. No knowingly doomed actual import, broad dependency build, cache reset, pin change, gate bypass or duplicate hosted job was launched. Existing workflow observations are saved separately at their queried live head; they cannot qualify these unpublished candidate bytes.

| Phase | Follow-up disposition |
|---|---|
| Exact source and fixture identities / ancestry | Recorded and checked |
| Independent paper and source/API review | Completed; no mathematical or definite API error found |
| Rational served-price diagnostic, normal and optimized | PASS as a finite arithmetic diagnostic only |
| Fixture compilation | BLOCKED_ENVIRONMENT before execution |
| Candidate compilation | NOT_RUN |
| Rigid type, universe and binder comparison | NOT_RUN |
| Actual axiom and four-channel closure/origin audit | NOT_RUN |
| Fresh stock kernel and repeat/object comparisons | NOT_RUN |
| Independent dependency reconstruction | NOT_ESTABLISHED |
| Actual alternate checker | NOT_RUN |
| New qualified roots / original units discharged | 0 / 0 |

R2-02.01 through R2-02.08 are unchanged. Their four generic obstruction comparisons remain separate from the four actual physical-transfer comparisons. This follow-up relies on the actual R2 physical-integrality proposition at paper/source level but does not relabel any of the eight as freshly qualified. The prior five R3-02 candidate roots and their original qualification evidence are also preserved without promotion.

## 10. Dependency boundary and receiving handoff

The quantitative arithmetic chain is the retained marked product type, the actual B051/B052 operator type and gauges, the actual R2 seesaw/projector integrality bridge, and the generic `IndexDvd.comap`/`IndexDvd.sup` rules. The global assembly additionally uses the existing zero/unit branches, direct level Fourier branch, `sum_allowedLoss_mul_log_le`, and selected-prefix count.

The new proof bodies do not directly call the closing Bmu index theorem, `hybrid_short_index`, `exists_m48_hybrid_normalization`, `Data.short_forms` or any terminal. Imports and lexical inspection do not establish a transitive dependency exclusion. A complete type/value/structural/instance closure and origin audit is still required. All retained Alpöge / Claude / Anthropic attribution, upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, and Apache-2.0 origin remain explicit.

For R3-03, the delivered selected statement gives the existing `ExactShort` receiver its two missing inputs under these retained premises: the actual `IndexLe` bound and the original cap, on the same prefix. For R3-04, the local matrix theorem quantifies over every finite translate set and every eligible finite family, with no independence requirement. It can support a universal retained normalization composition without a claim of independent arithmetic. R3-05 may consume the same-family price after its own qualification and original receipt checks; no reselection or coefficient change is introduced here.

The smallest formal next task is to restore the exact compact-stage prerequisite source/object chain, qualify the unchanged R2 `physical-transfer` scope, and then qualify the three frozen follow-up fixtures and three candidate modules with the existing rigid comparators and origin policy. The existing Round 2 driver is deliberately fixed to 61 roots; this delivery supplies a separate proposed supplemental map for central versioned routing, not an edited acceptance stack.

The remaining mathematical work depends on the desired claim. The retained-input selected determinant bound needs no additional layer estimate at paper level. An **independent** B051/B052 supplier still requires an independent replacement for the marked type arithmetic. A **numerical surviving profile** requires a fully specified admissible datum and exact finite presentations of its local source, physical maps, integral targets and selected family. A **sharper optimum** would require a source-specific estimate of the additional physical kernel or a stronger determinant witness; none is inferred from complex rank.

`proof_acceptance=false`; `independent_supplier_admitted=false`.
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged.

## Evidence guide

- `R3_B051_B052_followup_manifest.json`: complete source/fixture identities, literal expectations, origin boundary, per-root phases and artifact references.
- `R3_B051_B052_followup_2026-12-10.patch`: incremental eight-path change from the prior R3-02 head.
- `R3_B051_B052_followup_evidence_2026-12-10.zip`: candidate and baseline source snapshots, full derivations, peer interfaces, runtime inventory, diagnostic commands/results, cumulative source patch, Git bundle and checksum index.
- `followup/kernel-work/ACTUAL_MARKED_QUOTIENT_RESEARCH.md`: endpoint, actual operator/gauge path, ramified and kernel analysis.
- `followup/lift-work/ACTUAL_LIFT_COORDINATE_DERIVATION.md`: lift authentication, coordinate quotient, determinant and all-embedding metric boundaries.
- `followup/evidence/feasibility/FEASIBILITY_AND_INTERFACES.md`: exact Data feasibility, peer status and qualification prerequisites.
- `R3_B051_B052_followup_delivery_receipt.json`: uploaded file identities and verified destination/byte/hash readbacks after delivery.
