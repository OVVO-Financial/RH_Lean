# Explicit source forward construction and native analytic return

Status: the complete hosted source workflow passed at
`ecec9ebdae7e050dbdf556232de3dd617cdff981`. The source-derived forward
producer, original complete native window bound, literal Mathlib RH
consequence, direct signed NNS and candidate-removal consequences, theta
recovery, actual qualified paired-test selection, short-form integral span,
paired-determinant primitive, closed direct psi bound and four new
Chebyshev/Li consequences all passed warnings-fatal Lean 4.35.0 compilation
and independent kernel replay together. Both native prerequisite jobs
passed. The exact current receipt and earlier receipts are below.

This is an auxiliary source-derived proof. The physical Hasse attachment
and the production native RH acceptance contract are not complete. In
particular, the verified generic paired-determinant primitive does not
assert the remaining source/physical lattice inclusion.

The subsequent [Chebyshev integer and Li-fan attachment](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md)
exposes the direct psi bound before the smoothed return, then applies the
existing square-theta Abel and floor-Li bridges. The new closed psi wrapper
first passed at `930b8eac5a7dca8c828be05a2b74c26336a81586`; the complete
repaired Li helper then passed at the current verified code revision above.
The older b30 receipt below predates this addition.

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

## Chebyshev and Li extension: complete verified receipt

[Run 46438045969, compact job 141917096747](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46438045969/job/141917096747)
completed successfully at code head
`ecec9ebdae7e050dbdf556232de3dd617cdff981`. Native prerequisite jobs
`141915239571` (Lean 4.34.1) and `141915240381` (Lean 4.35.0) also
succeeded. All ten source-phase modules freshly compiled with warnings
fatal and passed independent `leanchecker` replay. Every required final
success marker and closure-file gate passed.

The source and compiler pins remain `72fead102f663d5c7a407964a13dc0cf9d977207`,
Lean 4.35.0, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The changed source blobs checked by this extension are:

| Source | Verified Git blob |
| --- | --- |
| RHLean/Analysis/AlpogeThin/NativePrincipalSpectralReturn.lean | `0d794dc9d34259d04933de0db4965b5e79692d55` |
| NativeForwardHeightCut.lean.in | `2b227414a516734a6938730894314160c946a794` |
| SourceForwardHeightReturn.lean.in | `81ae13fb1fb84e76d88cb4c83f05e7331a4bc369` |
| SourceChebyshevLiFanReturn.lean.in | `d1952b98e331a03127683dbd36d52bdb076e7e03` |
| stage_native.py | `85acff3988ee27ac36a4b449b8b1a4c5c23a4cc0` |

The templates and staging script are in `scripts/alpoge_forward_height`
(the spectral source has its full path above). The staged research imports
use hierarchical `research.X` module names in place of the original single
escaped `«research.X»` names. Only import spellings change in those staged
research sources and the final helper; their declaration and proof text is
retained. The manifest records original and staged SHA-256 hashes.

All five new closed roots below have exactly `propext`, `Classical.choice`
and `Quot.sound` as transitive axioms. Their complete type-and-body closures
require the actual constructed forward producer and the direct psi proof;
the original exact target checks and exclusions of terminal RH inputs,
geometric placeholders and the classical von Koch criterion all passed.

| New checked declaration, under RHLean.Analysis | Closure count |
| --- | ---: |
| SourceForwardHeightReturn.nativePNTError_vonKoch | 209205 |
| SourceChebyshevLiFanReturn.chebyshevInteger_vonKoch | 209222 |
| SourceChebyshevLiFanReturn.squareEndpointVonKoch | 209353 |
| SourceChebyshevLiFanReturn.primeLiVonKoch | 209393 |
| SourceChebyshevLiFanReturn.floorLiBacklog_vonKoch | 209390 |

All prior core and helper closure counts in the b30 receipt below were
reproduced unchanged. The final helper emitted
`SOURCE_CHEBYSHEV_LI_FAN_RETURN_CHECKED`, passed its independent replay,
and then passed every final marker and required-file check.

The [complete source replay artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46438045969/artifacts/15390775924)
has ZIP SHA-256
`ff1ea1e1240642e6cf36663c8d4faa88cad184e02e06c463cb08b2f71a6f33ec`.
The [native port and staging manifest](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46438045969/artifacts/15389041168)
have ZIP SHA-256
`046ed130281d8c73974424d7cca8aeedd6f74eb2e94c022d5b7c108c0efa5265`.

This is the current successful code receipt. Subsequent documentation-only
updates preserve that exact checked code revision. The new roots prove the
actual arithmetic bounds described in the companion Chebyshev note; they
do not instantiate the old two-direction `ClassicalVonKochRHCriterion`
interface, assert the physical Hasse/source-map identification, or install
the production native RH root.

## Complete verified receipt

[Run 46365150738, compact job 141669815364](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46365150738/job/141669815364)
completed successfully at code head
`b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`. The native 4.34.1
prerequisite job `141669024458` and the isolated native 4.35.0 port job
`141669024684` also completed successfully. All nine source-phase modules
compiled with warnings fatal and passed independent `leanchecker` replay;
every final success-marker and closure-file check passed.

The environment uses Lean 4.35.0, source revision
`72fead102f663d5c7a407964a13dc0cf9d977207`, and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The checked source blobs are:

| Template | Verified Git blob |
| --- | --- |
| SourceForwardHeightConstruction.lean.in | `28777747f5460e66aa0a8d4708b05393bdb91870` |
| SourceForwardHeightReturn.lean.in | `78f25ec6debe314fba7c1cb303b214d45571de0d` |
| SourceThetaJetRecovery.lean.in | `dee0c4cb768bdcc539e5303538ea37152e1d405e` |
| SourcePairedTestSelection.lean.in | `83e2d7e64f7950e88ff01edfaf768c6e17d272be` |
| SourceShortFormIntegralSpan.lean.in | `e76444fd972add8af54274a830f206ac57a0a807` |
| SourcePairedOneDeterminant.lean.in | `2ea835e1aadbf6e584dcb79d57df9d8a4fc2536b` |

Each root below printed exactly `propext`, `Classical.choice`, and
`Quot.sound` as its transitive axioms. The closure audit follows types
and proof bodies, including opaque bodies.

| Checked declaration | Type-and-body closure count |
| --- | ---: |
| SourceForwardHeightConstruction.forwardHeightComparison | 144351 |
| RHLean.Analysis.SourceForwardHeightReturn.smallEpsilonWindow | 209864 |
| RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis | 210014 |
| RHLean.Analysis.SourceForwardHeightReturn.principalCyclic_and_NNS | 209967 |
| RHLean.Analysis.SourceForwardHeightReturn.candidateRemoval | 209883 |
| SourceThetaJetRecovery.synthesis_evaluation | 67222 |
| SourceThetaJetRecovery.evaluation_injective | 67223 |
| SourcePairedTestSelection.common_rank_one_test | 126699 |
| SourceShortFormIntegralSpan.short_forms_integral_span | 152730 |
| SourceShortFormIntegralSpan.short_forms_integer_recombination | 152731 |
| SourcePairedOneDeterminant.one_determinant_paired | 40058 |

The native coefficient-choice, determinant-choice and Auerbach roots also
passed, with closure counts 6118, 10091 and 22762. The repaired paired
determinant theorem emitted `SOURCE_PAIRED_ONE_DETERMINANT_CHECKED`,
completed its independent replay, and passed the final required-file gate.
Its hypotheses still include actual paired output membership, the original
complete basis, the actual scalar-height estimate, and the allowance for
every finite subset. No physical source-map identification was added as a
conclusion or silently supplied as an instance.

The [complete preserved artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46365150738/artifacts/15352114035)
has ZIP SHA-256
`2dfe86c68541764f5516753faa1606d2c0b30484aced3f8ef4e78ab358b6e3ef`.
This is the complete receipt preceding the Chebyshev extension. Subsequent
documentation-only updates do not change which code was replayed. The
earlier receipts below preserve the development record and their exact
limitations; their later-helper failures are resolved by this run.

## Direct Chebyshev psi return verified; initial Li helper repair

[Run 46433406496, compact job 141901640633](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46433406496/job/141901640633)
ran at `930b8eac5a7dca8c828be05a2b74c26336a81586`. Both native
prerequisites passed, as did the exact determinant cut and the original
native windows. The source return then freshly compiled and independently
replayed the new closed theorem
`RHLean.Analysis.SourceForwardHeightReturn.nativePNTError_vonKoch`.
Its exact target has one nonnegative constant for every natural N>=2;
its type-and-body closure contains 209205 declarations and has only
`propext`, `Classical.choice`, and `Quot.sound` as axioms. The original
source forward, window, RH, NNS and candidate roots retained closure
counts 144351, 209864, 210014, 209967 and 209883 respectively. Every
existing source extension also freshly compiled and passed kernel replay.

The final `SourceChebyshevLiFanReturn` module failed at three elementary
inequality expressions: an implicit nonnegative multiplier and the side
of addition were not elaborated as intended. Its Chebyshev-integer root
elaborated with the standard three axioms and closure count 209222, but
the failed module was not replayed and that root is not called verified
by this receipt. The failed object was deleted by the existing harness.
The repair at `ecec9ebdae7e050dbdf556232de3dd617cdff981` changes only
those three expressions, preserving all statements, constants and guards.
The new helper blob is `d1952b98e331a03127683dbd36d52bdb076e7e03`.

The [partial-run artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46433406496/artifacts/15389110292)
has ZIP SHA-256
`70b4f7bf6dd08353ff43364d548347ad1c2b76264293ba151badb58e64d4261a`.
This is a partial successful return inside an overall failed workflow,
not a success receipt for the full Li attachment.

## First verified core receipt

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
it changes no proof body, heartbeat limit or audit guard. At that revision,
the repaired module still required its own successful replay.
SourceShortFormIntegralSpan was not reached in that run. Their later
successful receipts are recorded below and in the complete receipt above.

The [expanded replay artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46356845049/artifacts/15349639146)
has ZIP SHA-256
`7b48dc060a362a915e6cdfdbe7f98912b8a68644e548b89a8f9be8547d0af043`.
The two native prerequisite jobs on Lean 4.34.1 and 4.35.0 both succeeded.
The later helper failure does not turn the completed core, native-consequence
or theta replays into unverified claims, nor is the whole workflow called
successful.

## Short-form integral span verified

[Run 46360844301, compact job 141656157402](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46360844301/job/141656157402)
checked head `0be90a9c2a4dd131ee05f0e4d7f78a11f0ac1a8b`. The source
construction, expanded native return, native paired-choice helpers and theta
recovery all passed again with their preceding closure counts unchanged.
The independent-extension harness then reached and verified
SourceShortFormIntegralSpan for the first time. Its exact source blob is
`e76444fd972add8af54274a830f206ac57a0a807`.

| Closed declaration | Checked type-and-body closure count |
| --- | ---: |
| SourceShortFormIntegralSpan.short_forms_integral_span | 152730 |
| SourceShortFormIntegralSpan.short_forms_integer_recombination | 152731 |

Both declarations compiled with warnings fatal, printed exactly `propext`,
`Classical.choice` and `Quot.sound`, passed the required-producer and
forbidden-endpoint audit, and passed independent `leanchecker` replay.
The proof reconstructs the actual rational normalizer, projected Poincare
maps and short integral spanning set. The original index allowance now
holds on their entire integer span, and hence under any finite integer
matrix recombination, without a new index charge. Its closure excludes
`Data.short_forms` itself as well as the original forward and terminal
endpoints; the listed arithmetic producers are genuinely used.

The whole job failed because SourcePairedTestSelection had one remaining
warnings-fatal diagnostic: the explicit `inner_add_left` simp argument
was redundant. Its theorem and closure audit elaborated, but its failed
fresh compile was not independently replayed and is not called verified.
The repair removes only that redundant argument, preserving the statement,
proof strategy and all verification gates. Both native prerequisite jobs
succeeded. The successful short-form replay occurred after the independent
paired-test failure, as the revised fail-closed harness permits.

The [preserved artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46360844301/artifacts/15350902126)
has ZIP SHA-256
`0fe51efa2efb64662181cb3d416fdf33500588912af0182ed33152cb7aaa130e`.

## Actual qualified paired-test selection verified

[Run 46362961846, compact job 141662822930](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46362961846/job/141662822930)
checked head `0e4c9847c7cadba22b86b15db8f1c10f01cdfbea`. The repaired
SourcePairedTestSelection, blob `83e2d7e64f7950e88ff01edfaf768c6e17d272be`,
compiled with warnings fatal and passed independent kernel replay. Its
actual qualified `common_rank_one_test` closure has 126699 declarations
and exactly `propext`, `Classical.choice`, and `Quot.sound` as axioms.
The paired coefficient, determinant-selection and Auerbach closure counts
are 6118, 10091 and 22762. Their success markers were emitted and the
selected test retains the source's actual `IsTestForm`, conjugate
readings, original rank-one projection and unchanged denominator allowance.

The core forward/native return, theta recovery and short-form span all
passed again with unchanged counts. Both native prerequisite jobs passed.
The overall job failed later in the first attempt at the new
SourcePairedOneDeterminant. Its diagnostics concerned an unqualified
conjugation name, an explicit matrix-entry cast, and a redundant simp
argument. The incomplete proof was rejected by the dependency audit and
was not independently replayed. This receipt therefore verifies the
qualified test attachment, but does not verify the new determinant lemma.

The [preserved artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46362961846/artifacts/15352255544)
has ZIP SHA-256
`cabf2379843c33d09dd2ecd95395bf94695ec63032c9218435b864385709f0bc`.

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
warnings-fatal hosted compilation, dependency audit and independent replay
passed at `0be90a9c`, as recorded above.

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

For this same-output-lattice route, the remaining quantitative comparison
concerns the actual qualified mixed-test content. Source `DenominatorLe` bounds the projected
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

## The direct paired route also cancels the saturated Gram

Section 21 supplies the actual complete first test table. At integral class
representatives, the output point forms with integer Fock values satisfy
`F* Z = h_out O_Z`, where `h_out` is the hook of the actual output Weyl
representation and `O_Z` is the adjusted coordinate table of the saturated
output frame. Its maximal minors generate the semilocal unit ideal. The
first evaluation content is therefore exactly `|j(h_out)|^d`, without
an additional class-order multiplier. This is a composition of the actual
`inner_pointForm`, delta-form and Weyl/Fock identities.

The qualified second table has the explicit algebraic form
`Q_theta(s) = s X0 (Z* X0)^-1`. Its evaluation is `s I`, and its projection
is `s Z (Z* Z)^-1`. For a common integral second-table approach, the exact
condition is that its adjusted output table
`s O_X0 (Z* X0)^-1` is integral. The finite theta recovery composes with
the actual kernel and period maps, but bounds its own image lattice; it
does not by itself pay the clearing scalar for this particular saturated
dual. This remains an optional route, not a necessary obstruction to the
permitted direct determinant argument.

The stronger construction in section 21.4 avoids that second-table
integrality condition. Put `G = Z* Z` and `Z# = Z G^-1`. Semilocal
saturation supplies integral combinations of the actual first point/Fock
tests whose projections are `h_out Z#`. On the two existing anchored
sectors use target bases `diag(h_out Z#, Z)` at `j` and
`diag(Z, h_out Z#)` at its conjugate place. Their cross Gram is exactly
`h_out I_(2d)`, so their paired inner products are integral. These are
projected test lattices; they are not asserted to be two lattices of
integral output forms or a proof of the stronger retained `IndexLe`.

The explicit recovery determinants satisfy

    |j(det R_j)| |j^c(det R_jc)| = |j(h_out^(2d) / D_theta)|.

Thus the saturated Gram cancels in each recovery determinant, and the
source-frame phase cancels in the paired product. The direct proof of
`one_determinant` can use that paired product. It does not require an
ambient isometry or separately priced inverse coefficient matrix.

The sufficient finite allowance for these hooked targets is section
(21.17):

    log |j(D_theta (conj chi * chi)^k / h_out^(2d))| <= 2 e_l,
    sum_(l in U) e_l <= delta_original for every finite U.

Here `D_theta` is the unchanged complete physical Gram determinant,
`chi` is the actual source complement scalar, and `k` is the original
complement count. The original metric scalars, both amplitude
determinants, anchors, pivots, unserved labels and rank-zero scalar factors
remain in the complete population. For a fixed integer hook its displayed
finite bill sums to `2d log h_out`; no uniform estimate for a varying
family is assumed. The aggregate bound on the original allowance is not
proved by this dual-lattice construction alone. Negative credits at
unrelated primes cannot be spent under the uniform finite-sum condition.
The next section prices a different balanced target and proves a native
finite allowance for the complete physical sectors. The source-derived
native return and the source-backed complete scalar bound above retain
their separate proved statuses.

## The complete native finite allowance can be paid

Section 22 of the theta recovery attachment balances the target bases as
`diag(h_out Z#, Z/h_out)` and `diag(Z/h_out, h_out Z#)`. Their cross Gram
is the identity, and the product of the paired recovery determinant
norms is exactly `|j(D_theta^-1)|`. Both the saturated Gram and the
hook have disappeared. The target sets need not be integral output-form
lattices: their required paired integrality is proved directly. For
positive rank, reciprocal rescaling by a nonzero complex root preserves
that cross pairing and converts the paired determinant inequality into
the individual lower bounds of the literal `one_determinant` theorem.

There is also a direct formal version of the paired argument in
[SourcePairedOneDeterminant.lean.in](../scripts/alpoge_forward_height/SourcePairedOneDeterminant.lean.in).
It retains the complete basis, original dimension, all-conjugate Gram
bound, actual complementary scalar, complementary exponent, and the
allowance for every finite subset. Its conclusion is exactly the source
height allowance `alpha + 2 delta + k g`. The proof evaluates the actual
paired integral Gram determinant and follows the original height algebra.
This is a primitive determinant inequality. Its repaired source blob
`2ea835e1aadbf6e584dcb79d57df9d8a4fc2536b` passed fresh warnings-fatal
compilation, its 40058-declaration dependency audit, and independent kernel
replay at `b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`, as recorded in the
complete receipt. The statement and every audit gate were preserved. The
physical application in section 22 remains a paper construction; the generic
formal theorem does not certify its missing source-map attachment.

For the original common-price physical block, put `d = r + 1` and keep
its two retained stars, of total rank `n = 2r`, with the two existing
restored anchors, `k = 2`. Keep the actual positive rational price `Q`
and the measured Hasse Gram determinant `Delta`. Write
`P_M = product p^max(alpha_p,beta_p)`, `P_D = product p^beta_p`, and
`P_E = product p^alpha_p`. The native complementary scalar is
`chi_native = Q^(-1/2)` and its exact height allowance is `-log Q`.
It is not identified with the source's `crude_rows` scalar.

For both the integral capacity fit and the stronger reciprocal-gain fit,
the complete amplitude product `P_M P_s` is integral at every embedding.
In the gain fit this follows explicitly from

    M_p s_p = p^(max(alpha_p,beta_p)+beta_p-alpha_p) v_p^alpha_p,

whose rational exponent is nonnegative and whose `v_p` is an algebraic
integer. The complete determinant is
`D_theta = Q^(2d) Delta^2 P_M^2 |P_s|^2`. Therefore the original allowance

    e_Q,p = r max(-v_p(Q),0) log p,
    delta_Q = r log den(Q)

satisfies the paired finite determinant bound and every finite-subset
sum bound, with `n` and `k` unchanged. This is a full recombination of
the existing sectors. It avoids the separate retained-pole correction;
it does not assert the stronger source `Data.IndexLe` on those rows.

Applying the forward argument gives the complete allowance

    2 log Delta + 2 log P_M + 2 log P_D + 2r log num(Q).

The gain fit has its separately proved native inverse height
`-2 log P_E`. Their combination consequently gives

    log R >= -log P_M - log Delta - r log num(Q),
    R = P_D / P_E.

The displayed unsigned factor is still present. The source reciprocal
lift-volume gain cannot be attached to this paired determinant, since
the metric-dual construction canceled that source volume factor.

Canceling the fixed unsigned sector from the maps has an exact finite
counterpart. With `Gamma = Q^r Delta`, the sharp remaining allowance is
`log den(Gamma R)`. Before that cancellation it is
`log den(P_M Gamma R)`, so the difference is exactly
`log gcd(P_M, den(Gamma R))`. Using the sharp normalized allowance in
the forward argument and the native reciprocal gives precisely
`0 <= 2 log num(Gamma R)`. Obtaining the stronger original-budget
conclusion after this normalization would require a separately proved
bound `log den(Gamma R) <= r log den(Q)`.

For the complete population, products are combined before taking the
denominator, preserving all credits between blocks at the same prime.
Original pivot norm costs, unserved labels and rank-zero scalar
restoration remain in the ledger. Thus the full native forward finite
estimate above is proved at paper level; the further arithmetic input
needed to remove its unsigned term has not been supplied by this
generic dual-lattice construction. The verified source-derived native
bound and the complete scalar consequence remain available through
their independent, explicitly identified source route.

Section 22.7 removes the common-price restriction for the two original
positive rational metric scalars. Put `a = q_plus q_minus`, use
`chi = a^(-1/4)`, and retain the original allowance
`delta_0 = (r/2)(log den(q_plus) + log den(q_minus))`. The height witness
is the actual algebraic number `a^(-1/2)`, whose conjugates have equal
modulus. The same full-amplitude integrality proves the finite estimate,
with original rank `2r` and complement count `2`. Its forward allowance is

    2 log(P_M P_D) + 2 log Delta
      + r(log num(q_plus) + log num(q_minus)).

After canceling the unsigned sector, the exact normalized allowance is
`(1/2) log den(S)` for the positive rational
`S = a^r Delta^2 R^2`. The original-budget comparison would therefore be
`(1/2) log den(S) <= delta_0`. Across the actual matrix population the
products `S_b` are combined before taking that denominator, and the
outside scalar ledger is preserved. This extension covers the given
rational metric prices without asserting an equality with an arbitrary
complex tested coefficient or with the source's arithmetic scalar.

## Exact extent of the remaining projected source comparison

The verified short-source inclusion has an actual intertwiner. Combining
`Data.seesaw`, `projectedPoincare`, and
`Data.iota_goodProjTranslate_apply` expresses
`Theta_theta (q projectedPoincare_s phi)` as the original finite integral
combination of translates of the complete-chain `B_mu` output. The
verified integer-span theorem applies to these same images with the
unchanged source allowance. Physical Hasse integer recombination adds no
index to that particular source inclusion.

The repaired map `gl_theta K0` instead belongs to a specified single-lift
cut. The actual triangle and `GoodFormTransfer` declarations supply the
complete-chain Gram identity and the product of lift-volume determinants.
They do not currently supply a map carrying the controlled-index
`B_mu` preimage module to that single-lift comparison-output lattice.

Even granting a lattice-preserving transfer of the short frame, the
remaining projected equation is exact. Put `M_theta = B_theta* B_theta`
and suppose the repaired comparison satisfies `B_theta* X0 = Gamma_theta`,
with the actual comparison scalars on its block diagonal. Then

    X0 W - B_theta F is orthogonal to range(B_theta)
      if and only if Gamma_theta W = M_theta F.

Consequently the required projected coefficient matrix is
`F = M_theta^-1 Gamma_theta W`, and

    det(Gamma_theta) det(W) = det(M_theta) det(F).

This calculation allows arbitrary off-cut terms and joint mixing of
columns between blocks. Valuations are taken only after the full
determinant identity, so credits at the same prime are preserved. Choosing
an already integral short-source `F` places the comparison scalar inside
`det(M_theta) det(F)` through this identity; it cannot also be counted as
an independent free gain. A useful stronger supplier would price the
actual joint inclusion of `M_theta^-1 Gamma_theta W` in the specified
short-source module at the original allowance, with the prescribed native
amplitude reading. The actual output `X0 W` must also meet its integral
test qualification. The current source trace has not established those
statements. This is a relative projected-lattice requirement; it imposes
neither an ambient isometry nor a separate absolute bound on every entry
of an inverse matrix.

## Verified closed native entry on the isolated compiler (2026-11-30)

Code commit `94d2eb5a8d60303e49a0bbf38cdfb042b3ec0798` passed the new
native-entry phase in [run 46452333288, job 141967608081](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46452333288/job/141967608081).
This is a verified closed construction, using the proved nonterminal
forward supplier and the original native #1205 consumer.

The two actual closed declarations are:

- `RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion.completeWindow`:
  `∃ K ε₁ : ℝ, 0 < K ∧ 0 < ε₁ ∧ SmallEpsilonWindowBound K ε₁`;
  its checked dependency closure contains **209,864** declarations.
- `native_riemannHypothesis : RiemannHypothesis`;
  its checked dependency closure contains **210,014** declarations.

Both roots use only `propext`, `Classical.choice`, and `Quot.sound`.
The module built at 16:03:44 UTC, passed warnings-fatal compilation at
16:06:08 UTC, and passed independent `leanchecker` replay beginning at
16:06:19 UTC. The unchanged `scripts/lean/NativeRHCompletion.lean` audit
then scanned **869,061** imported kernel declarations for external
terminal proofs and **61,420** declarations in the original #1205
conditional handoff. At 16:10:30 UTC it printed `NATIVE_RH_KERNEL_PASS`
for `native_riemannHypothesis`, with the closed `completeWindow` as its
window supplier and the same three axioms and 210,014-declaration closure.
The compact job finished successfully.

Artifact `alpoge-forward-height-research-cut`, ID **15397033361**, preserves
the proof and audit evidence; its SHA256 is
`e50db06daf96c1c25f625355aa16c6d6cd3f2084b2f22ae11ef967f7f398b29e`.
The arithmetic source remains pinned to
`72fead102f663d5c7a407964a13dc0cf9d977207`.

This receipt certifies the native-form closed endpoint and unchanged
auditor in the isolated **Lean 4.35.0** environment. Installation and
acceptance in the full production **Lean 4.34.1** environment remain
pending; this receipt does not change their status. The independent
identification with the original physical Hasse family remains **OPEN**.
