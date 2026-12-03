import «research.NativePairedComparisonGram»
import «research.NativePrimitiveSectionContent»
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
      [``StarQuotient.realized_relative, ``SignSchurHandoff.anchor_relative_price]),
    (``SharedBoundaryQuotient.decoder_independent,
      [``SharedBoundaryQuotient.boundaryPrefix_eq]),
    (``SharedBoundaryQuotient.decoder_columns,
      [``PhysicalJet.physical_decode, ``SharedBoundaryQuotient.decoder_inclusion,
        ``SharedBoundaryQuotient.boundaryRead_columns]),
    (``SharedBoundaryQuotient.quotient_columns,
      [``SharedBoundaryQuotient.decoder_columns, ``StarQuotient.difference_star]),
    (``SharedBoundaryQuotient.decoder_section,
      [``PhysicalJet.physical_inverse, ``SharedBoundaryQuotient.boundaryRead_layers]),
    (``SharedBoundaryQuotient.decoder_common_section,
      [``SharedBoundaryQuotient.decoder_independent,
        ``SharedBoundaryQuotient.decoder_section]),
    (``SharedBoundaryQuotient.source_layer_realization,
      [``SharedBoundaryQuotient.decoder_common_section, ``Matrix.map_mul]),
    (``SharedBoundaryQuotient.quotient_section,
      [``SharedBoundaryQuotient.decoder_section,
        ``SharedBoundaryQuotient.difference_leafSection]),
    (``SharedBoundaryQuotient.quotient_surjective,
      [``SharedBoundaryQuotient.quotient_section]),
    (``SharedBoundaryQuotient.source_realization,
      [``SharedBoundaryQuotient.quotient_columns]),
    (``SharedBoundaryQuotient.decoder_energy,
      [``SharedBoundaryQuotient.decoder_entry_cap, ``PhysicalJet.physical_entry_cap]),
    (``SharedBoundaryQuotient.quotient_energy,
      [``SharedBoundaryQuotient.quotient_entry_cap,
        ``SharedBoundaryQuotient.decoder_entry_cap]),
    (``SharedBoundaryQuotient.shared_relative_price,
      [``SharedBoundaryQuotient.source_realization,
        ``StarQuotient.realized_relative_price]),
    (``PairedComparisonGram.gram_one, [``Matrix.mul_one]),
    (``PairedComparisonGram.projectedFrame_cross,
      [``Matrix.mul_nonsing_inv]),
    (``PairedComparisonGram.gram_projectedFrame,
      [``PairedComparisonGram.gram_dualFrame, ``PairedComparisonGram.gram_mul]),
    (``PairedComparisonGram.paired_gram_det_smul,
      [``PairedComparisonGram.paired_gram_det, ``Matrix.det_smul]),
    (``PairedComparisonGram.paired_gram_det_weighted_smul,
      [``PairedComparisonGram.paired_gram_det_weighted,
        ``PairedComparisonGram.paired_gram_det, ``Matrix.det_conjTranspose]),
    (``PrimitiveSectionContent.det_rectangular_mul, []),
    (``PrimitiveSectionContent.maximalMinorIdeal_mul_le,
      [``PrimitiveSectionContent.det_rectangular_mul]),
    (``PrimitiveSectionContent.maximalMinorIdeal_split,
      [``PrimitiveSectionContent.maximalMinorIdeal_mul_le]),
    (``PrimitiveSectionContent.maximalMinorIdeal_le_span_singleton_iff, []),
    (``PrimitiveSectionContent.decoder_section_map,
      [``SharedBoundaryQuotient.decoder_common_section]),
    (``PrimitiveSectionContent.layerSection_maximalMinorIdeal,
      [``PrimitiveSectionContent.maximalMinorIdeal_split,
        ``PrimitiveSectionContent.decoder_section_map]),
    (``PrimitiveSectionContent.layerSection_minors_dvd_iff,
      [``PrimitiveSectionContent.layerSection_maximalMinorIdeal,
        ``PrimitiveSectionContent.maximalMinorIdeal_le_span_singleton_iff]),
    (``PrimitiveSectionContent.layers_star, [``columns, ``StarQuotient.star]),
    (``PrimitiveSectionContent.sharedColumns_eq_layerSection_star,
      [``PrimitiveSectionContent.layers_star]),
    (``PrimitiveSectionContent.sharedColumns_maximalMinorIdeal,
      [``PrimitiveSectionContent.sharedColumns_eq_layerSection_star,
        ``PrimitiveSectionContent.maximalMinorIdeal_split,
        ``SharedBoundaryQuotient.decoder_common_section]),
    (``PrimitiveSectionContent.minorIdeal_transpose, []),
    (``PrimitiveSectionContent.minorIdeal_mul_left_le,
      [``PrimitiveSectionContent.det_rectangular_mul]),
    (``PrimitiveSectionContent.minorIdeal_mul_right_le,
      [``PrimitiveSectionContent.minorIdeal_mul_left_le,
        ``PrimitiveSectionContent.minorIdeal_transpose]),
    (``PrimitiveSectionContent.minorIdeal_sandwich_le,
      [``PrimitiveSectionContent.minorIdeal_mul_left_le,
        ``PrimitiveSectionContent.minorIdeal_mul_right_le]),
    (``PrimitiveSectionContent.pairing_minorIdeal_split,
      [``PrimitiveSectionContent.minorIdeal_sandwich_le]),
    (``PrimitiveSectionContent.native_pairing_minorIdeal,
      [``PrimitiveSectionContent.pairing_minorIdeal_split,
        ``PrimitiveSectionContent.decoder_section_map])]
  let forbidden := [`native_riemannHypothesis, `New.grh, `riemannHypothesis,
    `SourceForwardHeightConstruction.forwardHeightComparison]
  for (root, required) in roots do
    let n ← ForwardCutAudit.recordClosure (← getEnv) root required forbidden
      s!"native-star-quotient-{root}.closure.txt"
    logInfo m!"Checked native star quotient root {root}: {n} declarations"
  logInfo "NATIVE_STAR_QUOTIENT_KERNEL_PASS"
  logInfo "NATIVE_SHARED_BOUNDARY_QUOTIENT_KERNEL_PASS"
  logInfo "NATIVE_PAIRED_COMPARISON_GRAM_KERNEL_PASS"
  logInfo "NATIVE_PRIMITIVE_SECTION_CONTENT_KERNEL_PASS"


