import «research.NativeStarQuotientRealization»
import ForwardHeightAudit

open Lean Elab Command
open RHLean.Analysis.AlpogeThin.SlotProjector

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

run_cmd do
  let roots : List (Name × List Name) := [
    (``StarQuotient.difference_star, [``StarQuotient.star, ``StarQuotient.difference]),
    (``StarQuotient.amplitudeQuotient_det,
      [``TrueZeroSchur.amplitude_det, ``TrueZeroSchur.schur_det]),
    (``StarQuotient.amplitudeQuotient_det_pos, [``StarQuotient.amplitudeQuotient_det]),
    (``StarQuotient.addressRead_columns, [``columns, ``StarQuotient.addressRead]),
    (``StarQuotient.physicalQuotient_columns,
      [``PhysicalJet.physical_decode, ``StarQuotient.addressRead_columns,
        ``StarQuotient.difference_star]),
    (``StarQuotient.source_realization, [``StarQuotient.physicalQuotient_columns]),
    (``StarQuotient.realized_gram_det,
      [``WheelNNS.coDiv_eq, ``StarQuotient.amplitudeQuotient_det]),
    (``StarQuotient.realized_relative,
      [``TrueZeroSchur.augmented_det, ``StarQuotient.realized_gram_det]),
    (``StarQuotient.realized_relative_price,
      [``StarQuotient.realized_relative, ``SignSchurHandoff.anchor_relative_price])]
  let forbidden := [`native_riemannHypothesis, `New.grh, `riemannHypothesis,
    `SourceForwardHeightConstruction.forwardHeightComparison]
  for (root, required) in roots do
    let n ← ForwardCutAudit.recordClosure (← getEnv) root required forbidden
      s!"native-star-quotient-{root}.closure.txt"
    logInfo m!"Checked native star quotient root {root}: {n} declarations"
  logInfo "NATIVE_STAR_QUOTIENT_KERNEL_PASS"
