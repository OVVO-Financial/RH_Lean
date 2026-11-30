#!/usr/bin/env bash
# Isolated hosted replay only; never changes the native Lean environment.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
upstream="$(cd "${1:?pinned upstream checkout required}" && pwd)"
phase="${2:-compile}"
pin=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git -C "$upstream" rev-parse HEAD)" = "$pin"
cd "$upstream/grh-compact"
# The installer runs in a child shell. GITHUB_PATH takes effect next step.
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
ulimit -s unlimited
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
python3 - <<'PY'
import json
from pathlib import Path
m = json.loads(Path("lake-manifest.json").read_text())
assert any(p["name"] == "mathlib" and p["rev"] ==
    "56a005855ea17e0b0958f73ec801ae140b0a1679" for p in m["packages"])
PY
case "$phase" in
  fetch)
    bash "$root/scripts/ci/install_pinned_lean_retry.sh"
    if [[ ! -f .lake/packages/.rhlean-compact-mathlib-complete ]]; then
      lake exe cache get
      touch .lake/packages/.rhlean-compact-mathlib-complete
    fi
    ;;
  dependencies)
    # Deliberately do not build LongForms, New.Main, Main or Challenge.
    lake build New.Exchange.CrudeRows New.Endgame.ShortAndEnough \
      New.Selmer.FitTwistsExist New.Rows.LiftVolumeHeight New.Data.DataExist Statements
    ;;
  native-port)
    python3 "$root/scripts/alpoge_forward_height/stage_native.py" "$PWD"
    lake build RHLean.Analysis.AlpogeNativeBoundConsequences \
      RHLean.Analysis.AlpogeThin.NativeExistingRecoveryPayment \
      RHLean.Analysis.AlpogeThin.NativePrincipalSpectralReturn \
      RHLean.Analysis.NativePNTTransfer \
      research.VF_MID_DIRECT_DISCREPANCY_ABEL research.VF_MID_FLOOR_LI_DISCRETE_BACKLOG \
      New.Endgame.OneSidedCriterion ForwardHeightAudit
    lake env lean --root=src -DmaxHeartbeats=4000000 --tstack=400000 \
      -o .lake/build/lib/lean/FixedTwistResidue.olean src/FixedTwistResidue.lean
    test -s fixed-twist-kernel-closure.txt
    lake env leanchecker --verbose FixedTwistResidue
    ;;
  joint)
    python3 "$root/scripts/alpoge_forward_height/stage_native.py" "$PWD"
    lake build RHLean.Analysis.AlpogeThin.NativeForwardHeightCut \
      2>&1 | tee "$root/alpoge-native-forward-height.log"
    grep -F "NATIVE_FORWARD_HEIGHT_HANDOFF_CHECKED" "$root/alpoge-native-forward-height.log"
    test -s RHLean.Analysis.ForwardHeightReturn.smallEpsilonWindow_of_forward.closure.txt
    test -s RHLean.Analysis.ForwardHeightReturn.riemannHypothesis_of_forwardHeightComparison.closure.txt
    lake env leanchecker --verbose RHLean.Analysis.AlpogeThin.NativeForwardHeightCut \
      2>&1 | tee -a "$root/alpoge-native-forward-height.log"
    ;;
  source-construction)
    # Auxiliary closure from the actual pinned arithmetic producers. This does
    # not assert the still-required physical Hasse identification or change the
    # native production acceptance target.
    python3 "$root/scripts/alpoge_forward_height/stage_native.py" "$PWD"
    : > "$root/alpoge-source-forward-height.log"
    check_source_module() {
      local source_module="$1"
      # Never replay a stale object after a failed fresh compilation.
      rm -f ".lake/build/lib/lean/$source_module.olean" "$source_module".*.closure.txt
      if ! lake env lean --root=src -DwarningAsError=true -DmaxHeartbeats=4000000 \
        -DmaxSynthPendingDepth=3 --tstack=400000 \
        -o ".lake/build/lib/lean/$source_module.olean" "src/$source_module.lean" \
        2>&1 | tee -a "$root/alpoge-source-forward-height.log"; then
        rm -f ".lake/build/lib/lean/$source_module.olean" "$source_module".*.closure.txt
        return 1
      fi
      lake env leanchecker --verbose "$source_module" \
        2>&1 | tee -a "$root/alpoge-source-forward-height.log"
    }
    # These modules form dependency chains; any failure stops the phase.
    for module in SourceForwardHeightConstruction SourceForwardHeightReturn NativePairedCoefficientChoice NativePairedDeterminantChoice NativePairedAuerbach; do
      check_source_module "$module"
    done
    # These extensions are independent. Collect each one's fresh
    # diagnostics, while still failing the entire phase on ANY failure.
    source_attachment_failed=0
    for module in SourceThetaJetRecovery SourcePairedTestSelection SourceShortFormIntegralSpan SourcePairedOneDeterminant SourceChebyshevLiFanReturn; do
      if check_source_module "$module"; then
        :
      else
        source_attachment_failed=1
      fi
    done
    if [[ "$source_attachment_failed" != 0 ]]; then exit 1; fi
    grep -F "SOURCE_FORWARD_HEIGHT_RETURN_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_FORWARD_HEIGHT_NATIVE_CONSEQUENCES_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_THETA_JET_RECOVERY_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_PAIRED_TEST_SELECTION_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "NATIVE_PAIRED_DETERMINANT_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "NATIVE_PAIRED_AUERBACH_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_SHORT_FORM_INTEGRAL_SPAN_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_PAIRED_ONE_DETERMINANT_CHECKED" "$root/alpoge-source-forward-height.log"
    grep -F "SOURCE_CHEBYSHEV_LI_FAN_RETURN_CHECKED" "$root/alpoge-source-forward-height.log"
    test -s SourcePairedTestSelection.common_rank_one_test.closure.txt
    test -s SourceShortFormIntegralSpan.short_forms_integral_span.closure.txt
    test -s SourcePairedOneDeterminant.one_determinant_paired.closure.txt
    test -s SourceForwardHeightConstruction.forwardHeightComparison.closure.txt
    test -s RHLean.Analysis.SourceForwardHeightReturn.smallEpsilonWindow.closure.txt
    test -s RHLean.Analysis.SourceForwardHeightReturn.principalCyclic_and_NNS.closure.txt
    test -s RHLean.Analysis.SourceForwardHeightReturn.candidateRemoval.closure.txt
    test -s RHLean.Analysis.SourceForwardHeightReturn.nativePNTError_vonKoch.closure.txt
    test -s RHLean.Analysis.SourceChebyshevLiFanReturn.chebyshevInteger_vonKoch.closure.txt
    test -s RHLean.Analysis.SourceChebyshevLiFanReturn.squareEndpointVonKoch.closure.txt
    test -s RHLean.Analysis.SourceChebyshevLiFanReturn.primeLiVonKoch.closure.txt
    test -s RHLean.Analysis.SourceChebyshevLiFanReturn.floorLiBacklog_vonKoch.closure.txt
    test -s RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis.closure.txt
    ;;
  native-completion)
    # Exercise the unchanged production theorem/closure audit against the
    # staged native entry point. This remains an isolated 4.35 check: it does
    # not substitute for the full production root on its pinned 4.34 compiler.
    python3 "$root/scripts/alpoge_forward_height/stage_native.py" "$PWD"
    completion=RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion
    lake build "$completion" 2>&1 | tee "$root/alpoge-native-completion.log"
    lake env lean --root=src -DwarningAsError=true -DmaxHeartbeats=4000000 \
      --tstack=400000 \
      -o .lake/build/lib/lean/RHLean/Analysis/AlpogeThin/NativeSourceForwardCompletion.olean \
      src/RHLean/Analysis/AlpogeThin/NativeSourceForwardCompletion.lean \
      2>&1 | tee -a "$root/alpoge-native-completion.log"
    lake env leanchecker --verbose "$completion" \
      2>&1 | tee -a "$root/alpoge-native-completion.log"
    printf 'import %s\n' "$completion" > src/RHLean.lean
    lake env lean --root=src -DwarningAsError=true \
      -o .lake/build/lib/lean/RHLean.olean src/RHLean.lean
    lake env lean -DwarningAsError=true "$root/scripts/lean/NativeRHCompletion.lean" \
      2>&1 | tee -a "$root/alpoge-native-completion.log"
    grep -F "NATIVE_SOURCE_FORWARD_COMPLETION_CHECKED" "$root/alpoge-native-completion.log"
    grep -F "NATIVE_RH_KERNEL_PASS" "$root/alpoge-native-completion.log"
    test -s native-rh-cone.jsonl
    test -s native-rh-module.txt
    ;;
  compile)
    cp "$root/scripts/alpoge_forward_height/ForwardHeightAudit.lean.in" ForwardHeightAudit.lean
    lake env lean -o .lake/build/lib/lean/ForwardHeightAudit.olean ForwardHeightAudit.lean
    cp "$root/scripts/alpoge_forward_height/ForwardHeightSpine.lean.in" ForwardHeightSpine.lean
    lake env lean -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 --tstack=400000 \
      -o .lake/build/lib/lean/ForwardHeightSpine.olean ForwardHeightSpine.lean \
      2>&1 | tee "$root/alpoge-forward-height-cut.log"
    cp "$root/scripts/alpoge_forward_height/ForwardHeightCut.lean.in" ForwardHeightCut.lean
    lake env lean -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 --tstack=400000 -o ForwardHeightCut.olean ForwardHeightCut.lean \
      2>&1 | tee -a "$root/alpoge-forward-height-cut.log"
    grep -F "FORWARD_HEIGHT_CUT_CHECKED" "$root/alpoge-forward-height-cut.log"
    test -s forward-height-kernel-closure.txt
    cp ForwardHeightCut.olean .lake/build/lib/lean/
    for module in ForwardHeightSpine ForwardHeightCut; do
      lake env leanchecker --verbose "$module" 2>&1 | tee -a "$root/alpoge-forward-height-cut.log"
    done
    ;;
  *) echo "Unknown replay phase: $phase" >&2; exit 2 ;;
esac
