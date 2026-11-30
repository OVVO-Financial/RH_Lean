# Explicit source forward construction and native analytic return

Status: the source-derived forward producer, the original complete native
window bound, the literal Mathlib RH consequence, and the direct signed NNS
and candidate-removal consequences passed warnings-fatal hosted Lean 4.35.0
and independent kernel replay at
`a877803373bf0052effa7ee113e1375eb782cbc7`. The theta recovery extension
also passed at that revision. The exact receipts are below.
This is an auxiliary source-derived proof; the physical Hasse attachment
and the production native RH acceptance contract are not complete. The
remaining paired-test and short-form integral-span extensions have separate
verification statuses.

## Exact construction

The new [construction](../scripts/alpoge_forward_height/SourceForwardHeightConstruction.lean.in)
has the literal closed type `ForwardHeightComparison`. It imports the existing
nonterminal `ForwardHeightSpine`, not the original source forward theorem,
`LongForms`, or a terminal RH/GRH theorem. Its arithmetic inputs come from the
[pinned compact source](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact).

For the original retained family of `n` independent rows in dimension `d`, the
construction proves:

1. `exists_integral_completion` keeps the original rows and adds precisely `k`
   rows, with `d = n + k`. It uses `Data.crude_rows`, the actual projected
   spanning family, and basis completion. The same nonzero scalar `c(theta)`
   makes every added row integral at every eligible finite place. Their
   untwisted squared norms at every conjugate are at most `exp(B)`, where
   `B = x^99 + x1^2 b^2`.
2. On the completed family, the original `IndexLe` matrix is the retained
   block and `(c(theta)/c(1)) I_k` is the complementary block. Hence the
   original retained index is unchanged and the scalar occurs exactly `k`
   times in the recombination determinant.
3. Actual integral class pairings, including the conjugate lattice, give the
   finite-place determinant bound. `one_determinant` yields the height budget
   `V + 2 delta + k(B + g)`, where the constructed scalar supplies
   `g = 4 m^2 t x^999`.
4. `completion_budget` uses the original rank quota and admissible scales:
   `k <= 4d/b^2` and `B + g <= b^3/4`. Thus the full complement costs at most
   `db`, giving exactly `V + 2 delta + db`.

Neither this completion nor its budget assumes `mainHeight`, a prime-error
estimate, or the desired forward inequality.

## Original native consumer

The previously verified #1214 bridge sources are carried into this branch from
`79256e4e967c9c32ed93b2c79982c3b99ca788eb`, without changing their conditional
statements or dependency guards. The additional
[return module](../scripts/alpoge_forward_height/SourceForwardHeightReturn.lean.in)
applies the constructed forward theorem to that bridge. Its closed
declarations are listed below. All four declarations passed at the expanded
verification revision recorded below.

- `RHLean.Analysis.SourceForwardHeightReturn.smallEpsilonWindow`, with the
  original `SmallEpsilonWindowBound 1 (1/4)` and complete real windows;
- `RHLean.Analysis.SourceForwardHeightReturn.principalCyclic_and_NNS`, with
  one constant controlling the principal cyclic source at every real point
  and the original signed NNS quantities at every integer endpoint;
- `RHLean.Analysis.SourceForwardHeightReturn.candidateRemoval`, with the
  existing estimate on every complete prime-containing candidate family;
- `RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis`, with exactly
  Mathlib's `RiemannHypothesis`, through the original #1205 consumer.

The two direct native consequences apply the constructed arithmetic producer
to the existing bridge. Their dependency guards explicitly forbid both the
new terminal RH theorem and the original #1205 RH consumer; those endpoints
are not used to obtain the native prime bounds.

The hosted replay compiles the new files with warnings fatal, records complete
kernel type-and-body dependency closures, checks required arithmetic producer
dependencies, rejects the deleted original forward theorem and imported
terminal results, permits only the three standard axioms, and runs the
independent Lean kernel checker. The core results below come from the actual
run, rather than from the existence of the source text.

The isolated source environment remains Lean 4.35.0 with the pinned Mathlib.
The repository's production environment and its terminal acceptance target are
unchanged. This source-derived return is deliberately not named or installed
as the production `native_riemannHypothesis`.

## Verified core receipt

[Run 46355482347, compact job 141639037743](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46355482347/job/141639037743)
checked these exact source blobs at head
`af4c1b8a87e838d26a8b85835e6429253806e28a`:

| Template | Verified Git blob |
| --- | --- |
| SourceForwardHeightConstruction.lean.in | `28777747f5460e66aa0a8d4708b05393bdb91870` |
| SourceForwardHeightReturn.lean.in | `0755268bade8e43e145e91f86e783d872b6b77b6` |

The construction compiled with warnings fatal and passed its independent
`leanchecker` replay. The return then compiled with warnings fatal, emitted
`SOURCE_FORWARD_HEIGHT_RETURN_CHECKED`, and passed its independent replay.
The next native helper modules ran afterward under the exact revision's
`set -euo pipefail` harness. Each of the following transitive axiom reports
was exactly `propext`, `Classical.choice`, and `Quot.sound`:

| Closed declaration | Checked type-and-body closure count |
| --- | ---: |
| SourceForwardHeightConstruction.forwardHeightComparison | 144351 |
| RHLean.Analysis.SourceForwardHeightReturn.smallEpsilonWindow | 209864 |
| RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis | 210014 |

The guard checked the exact `ForwardHeightComparison` and `RiemannHypothesis`
types, absence of remaining theorem premises, required actual arithmetic
producers, and exclusion of the original forward theorem and imported
terminal endpoints. The terminal proposition is the pinned
[Mathlib Riemann hypothesis definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/RiemannZeta.lean),
about zeros of its actual `riemannZeta`, excluding the negative even integers
and the pole at one. The completed native handoff and independent replays
are evidence for the source-derived route through the original #1205
consumer. They do not certify an equality with the physical Hasse family.

The overall job failed later, in SourceThetaJetRecovery, on two unused
section-variable diagnostics. That failure occurred after both successful
core replays. It is not a failure of either core theorem. The subsequent
repair explicitly removes those unused helper assumptions and preserves the
warning gate. No source core proof was changed for that repair.

The [preserved artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46355482347/artifacts/15348163761)
has ZIP SHA-256
`ccdeb2b2c778b3dce0ed84a44f9f440b404f44efe940c326953ea282ed2d19f5`.
Later additions to the return module, including the direct NNS and candidate
removal roots, require their own exact-revision verification; this receipt
does not retroactively cover them.

## Expanded verified receipt

[Run 46356845049, compact job 141643424878](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46356845049/job/141643424878)
checked the expanded return at head
`a877803373bf0052effa7ee113e1375eb782cbc7`. Its exact source blobs are:

| Template | Verified Git blob |
| --- | --- |
| SourceForwardHeightConstruction.lean.in | `28777747f5460e66aa0a8d4708b05393bdb91870` |
| SourceForwardHeightReturn.lean.in | `78f25ec6debe314fba7c1cb303b214d45571de0d` |
| SourceThetaJetRecovery.lean.in | `dee0c4cb768bdcc539e5303538ea37152e1d405e` |

The construction passed its independent replay. The expanded return then
compiled with warnings fatal and printed the exact three standard axioms
for each of its roots. The three previously recorded closure counts were
unchanged. The two additional closures were:

| Closed declaration | Checked type-and-body closure count |
| --- | ---: |
| RHLean.Analysis.SourceForwardHeightReturn.principalCyclic_and_NNS | 209967 |
| RHLean.Analysis.SourceForwardHeightReturn.candidateRemoval | 209883 |

The exact-type guard compares each new declaration with the original
conditional bridge after applying the closed forward producer. Thus the
original epsilon range, shared constant, all-real and all-integer
quantifiers, and complete prime-containing candidate-family hypotheses are
preserved. Their dependency closures exclude the newly proved terminal RH
theorem and the original #1205 RH consumer. The log printed
`SOURCE_FORWARD_HEIGHT_NATIVE_CONSEQUENCES_CHECKED` and
`SOURCE_FORWARD_HEIGHT_RETURN_CHECKED`, then independently replayed
SourceForwardHeightReturn before advancing to the next module.

The corrected theta module also compiled with warnings fatal, printed only
`propext`, `Classical.choice` and `Quot.sound`, and passed its independent
replay. Its exact recovery and injectivity closure counts are 67222 and
67223. The previously checked native paired-choice, determinant-choice and
Auerbach modules compiled and passed independent replay in this environment
as well.

The overall job failed afterward in SourcePairedTestSelection. Its first
diagnostics were two universe mismatches: the pinned `AuxPair` and
`LValueData` require index types in `Type`, while the candidate declared
`Type*`. The later errors and heartbeat timeouts followed those mismatches.
The repair changes those two declarations to the upstream-required universe;
it changes no proof body, heartbeat limit or audit guard. That repaired
module still requires its own successful replay. SourceShortFormIntegralSpan
was not reached in this run and remains pending.

The [expanded replay artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46356845049/artifacts/15349639146)
has ZIP SHA-256
`7b48dc060a362a915e6cdfdbe7f98912b8a68644e548b89a8f9be8547d0af043`.
The two native prerequisite jobs on Lean 4.34.1 and 4.35.0 both succeeded.
The later helper failure does not turn the completed core, native-consequence
or theta replays into unverified claims, nor is the whole workflow called
successful.

## Physical obligation preserved

The existing physical Hasse construction and its paid norm remain the primary
native route. A proof on the source's arithmetic rows does not identify those
rows with the physical family. The remaining attachment must preserve the
actual coefficient evaluation, qualified projection, integral recovery,
original retained rank, determinant reading and complete population. The
source-derived closure supplies a concrete forward mechanism against which
that attachment can be checked; it does not assert the missing equality.

## The complete scalar certificate follows at paper level

Section 19 of the
[theta recovery attachment](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md)
now derives the requested estimate for the literal original `R_full`.
It combines the verified forward producer with the already compiled
conditional principal-cyclic return, then uses the existing paper identity
`G_z(x) + (6/c) log R_full(x) = O(sqrt(x) log x)`. For every positive
epsilon this gives

    |(6/c) log R_full(x)| <= C_epsilon x^(1/2+epsilon)

at every sufficiently large real x, hence the original lower bound on
the complete windows `[Y,Y^(3/2)]`, with the constant chosen before the
window location. The product retains every original prime in `P*`,
including restored pivots, unserved labels and rank-zero scalar factors.
The literal fixed-six rounding contribution remains inside the existing
calibration error; no recentered certificate is substituted.

This closes the scalar estimate as a source-backed paper consequence.
The certificate/calibration identity has not become a new Lean theorem,
and the proof does not use a terminal RH theorem as an input. It also
does not establish the independent physical operator identification.

## Common qualified coefficient test

The additional native file
[NativePairedCoefficientChoice.lean](NativePairedCoefficientChoice.lean)
constructs a single choice among `u`, `v`, and `u+v` that attains both
nonarchimedean maxima. It also gives the two-stage choice of a common
section and a common functional inside the existing biadditive coefficient
pairing. It uses only coefficients zero and one, including at the prime two.

[SourcePairedTestSelection.lean.in](../scripts/alpoge_forward_height/SourcePairedTestSelection.lean.in)
applies that exact native file to the actual `AuxPair.IsTestForm`: its
all-place integral condition and `IsTested` condition are additively closed.
`common_rank_one_test` selects one actual qualified form for both conjugate
readings on `Y.trivialLift`, then applies the original
`DenominatorLe.rank_one_bound` with that form in both slots and the unchanged
allowance `beta`. This is a substantive preservation statement for the
original arithmetic projection, not a claim that the full physical Hasse
projection has already been identified with it.

The native paired-choice file passed hosted Lean 4.34.1 with warnings fatal
at `8eb60a8d02b856321d404d5f8750441a100c5dbe`,
[run 46343833085 / job 141601664408](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46343833085/job/141601664408).
The actual-source corollary remains submitted for isolated hosted verification.
Its replay retains the same warning, dependency and axiom guards and the
independent kernel check. The complete paper derivation, including the original period and
factorial factors, is in sections 10--11 of the
[theta recovery attachment](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md).

The additional [paired determinant selection](NativePairedDeterminantChoice.lean)
extends this construction to the literal determinant of an entire finite
coefficient table. It chooses both maximizing original row families internally
and constructs one square matrix attaining both nonarchimedean maxima. Each
row is an original row or the sum of two original rows; the row count and every
additively closed qualification are preserved. A second row induction gives
the original upper bound without a factor of two per row. This determinant
selection passed warnings-fatal hosted Lean 4.34.1 at
`fee495b436e6781f3198d91d51d3f5261a8567d3`,
[run 46351236833 / job 141625172323](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46351236833/job/141625172323).
Both printed transitive axiom reports are exactly `propext`, `Classical.choice`
and `Quot.sound`. Its verified source blob is
`866a1778d5df4b21040eef215e7de8ee7f457aef`.

The new [paired Auerbach recovery](NativePairedAuerbach.lean) implements the next
paper step from section 12.6: a nonzero minor of the actual complete table
produces a common invertible selected matrix `C`, both inverse identities, and
the bound at most one for every original row coordinate in `table * C^-1` at
both places. It uses the literal Cramer replacement-row determinant formula
and the verified complete-table upper bound. This extension passed
warnings-fatal hosted Lean 4.34.1 at
`834563f6f2415304f92891dfb546e6138bb85945`,
[run 46353623011 / job 141632745707](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46353623011/job/141632745707).
Its verified source blob is `dc77c481bf477b48e95766a55cd7640e07a5d55d`.
Both final transitive axiom reports are exactly `propext`, `Classical.choice`
and `Quot.sound`; the repeat check reused all 25 checked research modules.
It does not assign an index bound to the prescribed original lattice or
assert that the physical and source arithmetic maps agree.

The isolated replay changes only this new file's module import path and
records separate hashes of its original and staged text. It checks the
transitive proof closure and the standard-axiom restriction before the
independent kernel replay. The previously verified scalar choice file is
staged byte-for-byte.

## Actual short source images of the physical Hasse rows

Section 12.5 of the theta recovery attachment constructs a controlled
realization in the actual source row space. With the original incidence
map `E`, Hasse map `T`, inverse `R`, and a decoder `P` selecting one
existing address in each nonempty band, set `J = T E` and `L = P R`.
Then `L J = I`, `L` is integral, and its squared norm is at most `U^4`.
Choose independent actual short images `Y e_i = B_(s_i) phi_i`, with
`phi_i` in the source's small integral ramified spanning set. Subject
to the stated capacity condition, the common map `F = Y L` gives
`F (T X_D) = Y A_D` on the same original integer amplitude columns.

The primitive `IndexDvd.sup` used in `Data.short_forms` controls the
whole valuation-ring span of the images. Thus integral recombinations
retain the same uniform source allowance
`delta_src = |t| dim(Column) budget`, independently of the amplitude
sizes. The proposed
[integral-span extension](../scripts/alpoge_forward_height/SourceShortFormIntegralSpan.lean.in)
reconstructs that same source choice of `q`, `B`, and the small spanning
set, and exposes this stronger conclusion for the actual maps. Its
hosted compilation and dependency audit are pending.

The all-conjugate upper Gram comparison has explicit extra allowance
`n (Hshort + log m + 4 log U)`, where `m` is the physical band count
and `Hshort = mainHeight - D.m remainder + logB budget` is the original
cheap source bound. At each fixed twist, the full anchored physical
`D/E` determinant ratio is preserved exactly. These are paper
derivations on the constructed source images; they are not claimed as
newly compiled declarations.

Three comparisons remain explicit: the actual source index must fit
the required physical allowance, the original retained `n` must
satisfy the quota against the full source `rowDim`, and the native
fitted twist reading must match the source twist action with all
original scalar factors. A same-twist determinant identity does not
remove the cross-twist volume factor. On a proper selected span it is
the restricted ratio `zeta_Y`, not automatically the full source
composite volume. Every source completion direction and every
original physical pivot, unserved factor and rank-zero scalar stays
in the stated ledger.

## Actual comparison tests and the output lattice

Sections 15--18 of the theta recovery attachment give additional paper
constructions on the actual source maps. Write
`G_theta = u_theta* u_theta`, `C = A A*`, and `S = A* C^-1`, where
`u_theta* gl_theta = gamma_theta A` is the literal source comparison.
For an injective retained frame `Y`, the map
`gl_theta S G_theta Y` has projection `gamma_theta u_theta Y`.
Its source full-range testedness therefore becomes testedness on the
smaller retained range. If that range is invariant under the relevant
Rallis Hecke operators, its normalized coefficient map is the common
`K0 = S Y (Y* Y)^-1`, independent of the twist. Eligible direct sums
can be used; the rank need not fit in one eigensystem component.

The determinant of the projected pairing of `gl_theta K0` is exactly
`(conj(gamma_theta) gamma_theta)^m / det(Y* G_theta Y)`.
Normalizing its actual output table at every place above a prime by
Chinese remainders supplies an all-place integral first test family
and an integral tested second family, with precisely the output
minor-content determinant valuations. This does not charge an
absolute coefficient-table minor bound. It also does not discard the
saturated output Gram when passing from a pairing determinant to an
endomorphism determinant.

The number-field model needed here has a concrete source construction.
The signed theta kernel has fixed positive and negative degrees; the
CM-jet integrality theorems give a common nonzero clearing for its
finite-part evaluations. Weak approximation makes these evaluations
separate principal forms. A finite subsystem of their algebraic
equations describes the kernel of the adjoint lift, and orthogonal
complementation in the actual definite class/Weyl metric gives an
algebraic basis of the single-lift range. The normalized comparison
formula cancels the indefinite change of basis. This is a paper
composition of the identified source declarations, not a new hosted
Lean result. Its eligibility statements retain the actual Hecke,
label, row and Selmer witnesses.

These constructions supply actual source tests and their projected
finite determinant estimate on the specified eligible cuts. To finish
the independent physical attachment, that cut and its saturated output
lattice must still be compared with the original physical family at
its original determinant reading, index and paid norm. Algebraic field
descent does not supply the quantitative comparison. In particular the
source's genuine divisibility of `B_mu` before normalization, its loss
index, and its nearly full rank must not be replaced by an assigned
scalar gain on a primitive physical frame.

Section 18 checks the source rank quota against the complete original
incidence counts. The specific bare-star construction with an independent
source column for every band has missing fraction at least `1 / |P|`;
it therefore cannot meet the literal source quota when `b^2 > 4 |P|`.
The original translation-count parameter is genuinely free, but repeating
the rows does not improve that fraction or increase the rank of the
overlapping shared-address union. This does not rule out direct eligible-cut
or common-table methods.

For genuinely retained original anchors, the full square determinant
calculation also sharpens the earlier norm estimate: Hadamard gives
`M Hshort - sum log Delta_b - sum l_b log Q_b` relative to the original
physical Gram, with no `M log M` or additional Hasse loss. The source
integral-span result covers those anchor columns with the same source
index. Their actual retained rank and determinant must be stated; the
fitted cross-twist source factor still remains in the comparison.

## A paired construction cancels that cross-twist factor

Section 20 of the theta recovery attachment gives a further paper
improvement. On the two already present anchored sectors, let
`H = J* J` be the original measured physical Gram, let `B_theta` be an
actual source frame, and put `M_theta = B_theta* B_theta`. Use the maps
`B_theta` and `B_theta M_theta^-1 H` on those same two sectors.
Their complete Gram determinant is exactly `det(H)^2`, with the
original physical metric scalars and amplitude determinants included.
The restricted source volume factor cancels at every twist. No ambient
isometry or separate dual-column norm bound is required.

This identity supplies the direct `one_determinant` Archimedean premise:
the baseline complete determinant is the original positive rational
number and is fixed by every complex automorphism. It does not assert
the stronger all-conjugate positive covolume bound on a retained
subfamily required by the literal `ForwardHeightComparison` interface.
The existing retained columns and complementary anchors keep their
original counts; unserved and rank-zero scalar factors remain in the
complete ledger.

The finite-place calculation is also exact. In a common saturated
integral output basis `Z_theta`, write `B_theta = Z_theta C_theta` and
`G_sat = Z_theta* Z_theta`. The product of the two conjugate
recombination determinant norms is exactly the local norm of
`det(G_sat)^2 / D_theta`, where `D_theta` is the complete physical
Gram determinant. The phase of `det C_theta` cancels in that product.
The proof of `one_determinant` can use this paired product directly;
an individual phase estimate or an integral coefficient inverse is
not mandatory for that route.

The remaining quantitative comparison concerns the actual qualified
mixed-test content. Source `DenominatorLe` bounds the projected
pairing, and section 20 writes its determinant as the product of
the actual two evaluation determinants divided by `det(G_sat)`.
The repaired comparison family supplies tested full-rank evaluations,
but its integral normalization has an actual minor content; it has
not been shown to be a unit or to fit the prescribed joint native
allowance. Neither the scalar proof in section 19 nor the successful
source replay asserts that last identification. This is a narrower,
explicit remaining arithmetic obligation after an exact determinant
cancellation, rather than an assertion that a common-table route
is impossible.
