# Native retained forward-height comparison — exclusive proof contract

Status: the primary physical Hasse attachment in this contract remains OPEN.
The auxiliary source-derived forward supplier, original native window bound,
and literal Mathlib RH consequence have separately passed hosted Lean and
independent kernel replay; see the exact
[source proof receipt](SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129.md).
That proof is on the pinned source's actual arithmetic rows. It does not
assert the physical identification required below or change the existing
production proof acceptance gate. This branch is a stacked follow-up to
#1214, forked at ed5a930c0af61f23bc60cb4ae687c169869420bc.

## 1. Sole objective

Prove the forward determinant-height comparison on the actual retained arithmetic family and transport it to the literal compact Alpöge cut:

    HeightLe (V + 2 * δ + D.rowDim * D.b)
      (fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist))

Use the exact quantifiers and objects of `ForwardHeightComparison` in [ForwardHeightCut.lean.in](../scripts/alpoge_forward_height/ForwardHeightCut.lean.in). In particular, the same independent rows y, retained dimension n, rank quota (1 - 4/b²)d ≤ n, index δ, all-conjugate squared-covolume allowance V, fit family θ, and composite volumes must occur throughout. A proof for an arbitrary different native frame is insufficient. No new conditional interface or equivalent RH criterion is a deliverable.

## 2. Frozen inputs and source tether

- [Exact source cut](NATIVE_FORWARD_HEIGHT_EXACT_CUT_20261128.md), including its explicit native-transport and toolchain caveats.
- [Retained degree preimage](NATIVE_RETAINED_DEGREE_PREIMAGE_20261128.md): actual nonempty layers, original physical star columns, exact simultaneous clearing preimage, full root cost and determinant.
- [Paired coefficient height](NATIVE_PAIRED_COEFFICIENT_HEIGHT_20261128.md): exact paired test norms and local pairing price; these are not automatically the composite lift volume.
- Existing native integral completion, number-field integral descent, wheel fit/projector, and discrepancy ledger; reuse existing declarations and audits rather than duplicate them.
- Pinned upstream [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean), [CrudeRows.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean), and [OneDeterminant.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean), pin 72fead102f663d5c7a407964a13dc0cf9d977207. Extract the forward proof mechanism; do not import the original forward theorem as the claimed native supplier or any terminal RH/GRH theorem.

## 3. Single execution sequence

1. Identify the actual retained row family, its admissible source and target lifts, and the comparison maps to the upstream data. Establish that the maps preserve the very tested coefficients, pairing, class multipliers, fit twists, determinant ratio, rank and index used in the cut; prove any quantitative transport loss fits the existing allowance. In particular, verify compatibility with the fixed quadratic parameters of the compact proof; a moving native discriminant cannot simply be substituted.
2. Construct the actual d-n complementary rows, using measured native Schur complements and integral completion where valid. Prove the all-conjugate squared-norm bound exp(x1² b²) for the complementary rows and the completed basis bound exp(V + (d-n)x1² b²). Do not infer this from an ambient polynomial average or from a Gram identity for an unrelated family.
3. Establish the common twist-dependent integrality scalar gamma and the two integral pairings on the same completed basis. At every finite place prove the local recombination determinant bound exp(-e_p)|gamma|^(d-n) with the correct index sign and multiplicity. Use the actual retained preimage, including the root constraint, and the genuine source/target equivariance for any changed grading. No free replication, suppression of factorial poles, or substitution of a favorable test for a common compatible pair.
4. Prove the independent global height budget for |gamma|^(-2) with the original admissible scale inequalities and d-n ≤ 4d/b². Apply the one-determinant argument, with these exact inputs, to recover the forward inequality with the stated db allowance (or a rigorously justified bound that implies it). Do not assume the desired prime-error estimate to price the scalar or define a height equal to the target expression.
5. Discharge the literal cut with the resulting supplier, preserve the upstream reciprocal comparison and A/B/C cancellations, and replay the existing exact cut. Verify the native return to the complete real-clock G_z source and #1205 handoff in the appropriate toolchain. This integration is verification of the forward supplier, not a new research target. Any unclosed transport or compatibility obligation must be explicitly reported rather than called solved.

## 4. Acceptance and audit

- [ ] Native retained rows and complementary rows explicitly constructed and matched to the actual compact data; no new arbitrary witness parameters.
- [ ] Common integral pairing, local determinant lower bound and global scalar price proved on those rows at all places and all conjugates.
- [ ] Literal forward inequality proved independently, uniformly for the quantified family; every constant, sign, index, rank factor and loss accounted for.
- [ ] Exact forward cut discharged by that proof, not by importing the original upstream forward theorem or terminal RH/GRH.
- [ ] Strict type-and-proof-body dependency audit: no sorry, admit, unauthorized axioms or circular height definitions; only propext, Classical.choice and Quot.sound.
- [ ] Exact-head hosted cut replay and native compatibility/replay; preserve all existing native acceptance gates, complete-window quantifiers and human mathematical review.
- [ ] Report separately whether the forward supplier, native transport, analytic return and literal Mathlib RH theorem have actually been kernel-verified. A green documentation or finite-regression job is not proof closure.

At the starting head, the exact forward-cut workflow was cancelled and its
native RH completion and Lean source audits failed. Those were the initial
statuses, not the later source-derived verification recorded above. The
source proof receipt distinguishes the exact declarations actually replayed
from the physical attachment and production acceptance obligations that
remain open. The original contract commit itself contained no new proof.

Out of scope: new low/high splits, alternative RH equivalences, generic positivity/Parseval estimates, unrelated tensor deconstructions, new interfaces that merely restate the missing inequality, speculative numerical evidence as a substitute for proof, or changes weakening #1214's completion gate. No changes to #1214 itself are authorized by this follow-up.
