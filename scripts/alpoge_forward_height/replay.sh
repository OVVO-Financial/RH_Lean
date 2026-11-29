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
      RHLean.Analysis.AlpogeThin.NativePrincipalSpectralReturn New.Endgame.OneSidedCriterion
    cp "$root/scripts/alpoge_forward_height/FixedTwistResidue.lean.in" FixedTwistResidue.lean
    lake env lean -DmaxHeartbeats=4000000 --tstack=400000 \
      -o .lake/build/lib/lean/FixedTwistResidue.olean FixedTwistResidue.lean
    lake env leanchecker --verbose FixedTwistResidue
    ;;
  joint)
    cp "$root/scripts/alpoge_forward_height/NativeForwardHeightCut.lean.in" NativeForwardHeightCut.lean
    lake env lean -DmaxHeartbeats=4000000 --tstack=400000 -o NativeForwardHeightCut.olean NativeForwardHeightCut.lean \
      2>&1 | tee "$root/alpoge-native-forward-height.log"
    grep -F "NATIVE_FORWARD_HEIGHT_HANDOFF_CHECKED" "$root/alpoge-native-forward-height.log"
    cp NativeForwardHeightCut.olean .lake/build/lib/lean/
    lake env leanchecker --verbose NativeForwardHeightCut 2>&1 | tee -a "$root/alpoge-native-forward-height.log"
    ;;
  compile)
    cp "$root/scripts/alpoge_forward_height/ForwardHeightSpine.lean.in" ForwardHeightSpine.lean
    lake env lean -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 --tstack=400000 \
      -o .lake/build/lib/lean/ForwardHeightSpine.olean ForwardHeightSpine.lean \
      2>&1 | tee "$root/alpoge-forward-height-cut.log"
    cp "$root/scripts/alpoge_forward_height/ForwardHeightCut.lean.in" ForwardHeightCut.lean
    lake env lean -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 --tstack=400000 -o ForwardHeightCut.olean ForwardHeightCut.lean \
      2>&1 | tee -a "$root/alpoge-forward-height-cut.log"
    grep -F "FORWARD_HEIGHT_CUT_CHECKED" "$root/alpoge-forward-height-cut.log"
    cp ForwardHeightCut.olean .lake/build/lib/lean/
    for module in ForwardHeightSpine ForwardHeightCut; do
      lake env leanchecker --verbose "$module" 2>&1 | tee -a "$root/alpoge-forward-height-cut.log"
    done
    ;;
  *) echo "Unknown replay phase: $phase" >&2; exit 2 ;;
esac
