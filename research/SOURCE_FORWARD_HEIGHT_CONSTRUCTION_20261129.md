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
- `RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis`, with exactly
  Mathlib's `RiemannHypothesis`, through the original #1205 consumer.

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

These additions are submitted for hosted verification. Their replay retains
the same warning, dependency and axiom guards and the independent kernel
check. The complete paper derivation, including the original period and
factorial factors, is in sections 10--11 of the
[theta recovery attachment](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md).
