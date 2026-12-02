"""Stage only the native source imports of the forward-height return under Lean 4.35."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PRINCIPAL = "RHLean.Analysis.AlpogeNativeFourCharacterArithmetic"
CYCLIC = "RHLean.Analysis.AlpogeThin.NativeExistingRecoveryPayment"
CYCLIC_DATA = (
    "RHLean.Analysis.AlpogeThin.Formalism.SharpRestriction.RamificationFrobenius."
    "TotientGaloisClasses.ExplicitFormulaErrorOfHostConditions"
)
ROOTS = [CYCLIC, "RHLean.Analysis.AlpogeNativeBoundConsequences",
         "RHLean.Analysis.AlpogeThin.NativePrincipalSpectralReturn",
         "RHLean.Analysis.NativePNTTransfer",
         "research.VF_MID_DIRECT_DISCREPANCY_ABEL",
         "research.VF_MID_FLOOR_LI_DISCRETE_BACKLOG"]
IMPORT = re.compile(
    r"^(?:public |meta )*import\s+(?:all )?(?:«([\w.]+)»|([\w.]+))\s*$",
    re.MULTILINE,
)
QUOTED_RESEARCH_IMPORT = re.compile(
    r"^(import\s+)«(research\.[\w.]+)»([ \t]*)$", re.MULTILINE,
)


def lake_research_imports(text: str) -> str:
    # The original research harness emits flat `research.X.olean` files for
    # the single escaped name `«research.X»`. This isolated Lake library uses
    # the hierarchical name `research.X` and emits `research/X.olean` instead.
    # Change import spellings only; retain every declaration and proof body.
    return QUOTED_RESEARCH_IMPORT.sub(r"\1\2\3", text)


def original_range(text: str, start: str, stop: str) -> str:
    if text.count(start) != 1 or text.count(stop) != 1:
        raise ValueError(f"Native source boundary moved: {start!r} / {stop!r}")
    a = text.index(start)
    return text[a:text.index(stop, a)]


def stage(project: Path) -> None:
    manifest = {}
    pending = ROOTS.copy()
    while pending:
        module = pending.pop()
        if module in manifest:
            continue
        path = Path(*module.split(".")).with_suffix(".lean")
        source = (ROOT / path).read_text()
        text = source
        # Preserve the source bodies and fully qualified names. The original
        # modules also import unrelated second-Selberg and geometric suppliers.
        if module == PRINCIPAL:
            text = ("import Mathlib\nimport RHLean.Analysis.NativePNTSelberg\n\n" +
                    original_range(source, "noncomputable section", "/-- The true arithmetic GPsi") +
                    "end RHLean.Analysis\n")
        if module == CYCLIC:
            text = (f"import {CYCLIC_DATA}\nimport RHLean.Analysis.AlpogeNativeBoundHandoff\n\n"
                    "noncomputable section\nopen scoped BigOperators Classical\n"
                    "namespace RHLean.Analysis.AlpogeThin\n\n" +
                    original_range(source, "/-- Specialize the actual terminal upstream",
                                   "/-- The exact window normalization") +
                    "end RHLean.Analysis.AlpogeThin\n")
        text = lake_research_imports(text)
        target = project / "src" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        digest = lambda s: hashlib.sha256(s.encode()).hexdigest()
        manifest[module] = {"source": digest(source), "staged": digest(text)}
        for quoted, plain in IMPORT.findall(text):
            dep = quoted or plain
            if dep.startswith(("RHLean.", "research.")):
                pending.append(dep)
            elif dep.split(".")[0] not in {"Mathlib", "Lean", "Batteries", "Init"}:
                raise ValueError(f"Unexpected external import in {module}: {dep}")
    config = project / "lakefile.toml"
    if 'name = "RHLean"' not in config.read_text():
        with config.open("a") as f:
            f.write('\n[[lean_lib]]\nname = "RHLean"\n'
                    'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    if 'name = "research"' not in config.read_text():
        with config.open("a") as f:
            f.write('\n[[lean_lib]]\nname = "research"\n'
                    'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    # These are the same source files used by the isolated replay. Give the
    # native theorem an importable module and a standard Lake build target.
    for module in ("ForwardHeightSpine", "ForwardHeightAudit", "FixedTwistResidue",
                   "NativePairedCoefficientChoice", "NativePairedDeterminantChoice",
                   "NativePairedAuerbach",
                   "SourceThetaJetRecovery",
                   "SourcePairedTestSelection", "SourceShortFormIntegralSpan",
                   "SourcePairedOneDeterminant",
                   "SourceForwardHeightConstruction",
                   "SourceForwardHeightReturn",
                   "SourceChebyshevLiFanReturn",
                   "RHLean.Analysis.AlpogeThin.NativeForwardHeightCut",
                   "RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion"):
        path = Path(*module.split(".")).with_suffix(".lean")
        native_choice = module in {"NativePairedCoefficientChoice", "NativePairedDeterminantChoice",
                                   "NativePairedAuerbach"}
        source = (ROOT / "research" / path.name if native_choice
                  else Path(__file__).with_name(path.name + ".in"))
        original = source.read_text()
        text = original
        native_import = {"NativePairedDeterminantChoice": "NativePairedCoefficientChoice",
                         "NativePairedAuerbach": "NativePairedDeterminantChoice"}.get(module)
        if native_import is not None:
            old_import = f"import «research.{native_import}»\n"
            if not text.startswith(old_import) or text.count(old_import) != 1:
                raise ValueError(f"Native coefficient import boundary moved: {module}")
            text = text.replace(old_import, f"import {native_import}\n", 1)
        text = lake_research_imports(text)
        (project / "src" / path).write_text(text)
        if native_choice or text != original:
            digest = lambda s: hashlib.sha256(s.encode()).hexdigest()
            manifest[module] = {"source": digest(original), "staged": digest(text)}
        if "." not in module and f'name = "{module}"' not in config.read_text():
            with config.open("a") as f:
                f.write(f'\n[[lean_lib]]\nname = "{module}"\n')
    (project / "native-source-manifest.json").write_text(
        json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Staged {len(manifest)} native source modules")


if __name__ == "__main__":
    stage(Path(sys.argv[1]).resolve())
