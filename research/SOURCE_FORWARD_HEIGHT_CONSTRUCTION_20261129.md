# Explicit source forward construction and native analytic return

Status at submission: proof text submitted for hosted verification. This is an
auxiliary source-derived proof, not a claim that the physical Hasse attachment
or the production native RH acceptance contract is complete.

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
applies the constructed forward theorem to that bridge. Its proposed closed
declarations are:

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
independent Lean kernel checker. All these results must be reported from the
actual run; the existence of this source text is not verification.

The isolated source environment remains Lean 4.35.0 with the pinned Mathlib.
The repository's production environment and its terminal acceptance target are
unchanged. This source-derived return is deliberately not named or installed
as the production `native_riemannHypothesis`.

## Physical obligation preserved

The existing physical Hasse construction and its paid norm remain the primary
native route. A proof on the source's arithmetic rows does not identify those
rows with the physical family. The remaining attachment must preserve the
actual coefficient evaluation, qualified projection, integral recovery,
original retained rank, determinant reading and complete population. The
source-derived closure supplies a concrete forward mechanism against which
that attachment can be checked; it does not assert the missing equality.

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
