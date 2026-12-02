"""Stage the pinned nonterminal compact closure for a native Lean 4.34.1 experiment.

This only prepares source files. It never invokes Lean, changes dependency pins,
imports a terminal source theorem, or reports production proof acceptance.
Use a temporary copy of the complete native project, or pass --ci-ephemeral in
a GitHub Actions checkout. Existing native modules remain byte-for-byte intact.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PIN = "72fead102f663d5c7a407964a13dc0cf9d977207"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
PNT = "c39a751132c88b6e8080b74c74023fd95b3d8be0"
VENDOR = Path("vendor/alpoge_forward_height")
SOURCE_ROOTS = (
    "New.Exchange.CrudeRows", "New.Endgame.ShortAndEnough",
    "New.Selmer.FitTwistsExist", "New.Rows.LiftVolumeHeight",
    "New.Data.DataExist", "New.Endgame.OneSidedCriterion",
)
FORBIDDEN = {"Main", "Statements", "Challenge", "New.Main", "New.Endgame.LongForms"}
HELPERS = ("ForwardHeightSpine", "ForwardHeightAudit", "FixedTwistResidue",
           "SourceForwardHeightConstruction")
NATIVE = {
    "RHLean.Analysis.AlpogeThin.NativeForwardHeightCut": "NativeForwardHeightCut",
    "RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion": "NativeSourceForwardCompletion",
    "RHLean.Analysis.AlpogeThin.SourceMertensFrozenReturn": "SourceMertensFrozenReturn",
}
RESEARCH_ROOTS = ("research.MERTENS_CONVERSE_IDENTIFICATION",)
COMPLETION = "RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion"
IMPORT = re.compile(r"^(?:(?:public|meta|private) )*import\s+(?:all )?([\w.]+)\s*$", re.M)
QUOTED_RESEARCH_IMPORT = re.compile(
    r"^(import\s+)«(research\.[\w.]+)»([ \t]*)$", re.M)
MARKER = "-- BEGIN PINNED NONTERMINAL ARITHMETIC SOURCE"
COMPATIBILITY_NOTICE = (
    "/-\n"
    "RH_Lean compatibility adaptation of lsernau/grh-lean at\n"
    "72fead102f663d5c7a407964a13dc0cf9d977207.\n"
    "Modified for Lean 4.34.1 and Mathlib d13f23b7; exact changes and original/final\n"
    "hashes are recorded in the accompanying source provenance manifest.\n"
    "-/\n\n"
)

# Exact API-name compatibility with production Mathlib d13f23b7. These rules
# apply only after the original pinned Git blob has been verified below.
# HasUniqueDiv and IsAddTorsionFree have the same nsmul_right_injective field;
# the two IsAffineAddMonoid names are its actual old parent projections.
# The old matrix lemma has the same field specialization used at all three
# sites. The tensor lemma is the old spelling of the same rfl identity, and
# the rational integrality lemma at the sole use has base ring Z.
# Each tuple is (source token, production token, exact occurrence count).
SOURCE_COMPATIBILITY: dict[str, tuple[tuple[str, str, int], ...]] = {
    "Lib.Adelic.Adeles.LocalComponents": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.Adelic.CuspForms.CuspStep": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.Cohomology.Duality.Contraction": (
        ("HasUniqueDiv", "IsAddTorsionFree", 1),),
    "Lib.Cohomology.ProjectiveLine.LineChernClass": (
        ("HasUniqueDiv", "IsAddTorsionFree", 1),),
    "Lib.Cohomology.ProjectiveLine.NormalizationPullback": (
        ("HasUniqueDiv", "IsAddTorsionFree", 1),),
    "Lib.Cohomology.ProperBaseChange.ProperBaseChange": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.Cohomology.ProperBaseChange.ValuativeDensity": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.Cyclotomic.Kolyvagin.ComponentBound": (
        ("exists_isPrimitiveRoot", "exists_primitiveRoot", 1),),
    "Lib.DiscreteSeries.Bruhat.FloorGroups": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.DiscreteSeries.Theta.FischerDecomposition": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.GaloisRep.LocalGlobal.LocalTranslates": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.GaloisRep.Main.AttachedDeterminant": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.General.Algebra.FittingDuality": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.General.Geometry.Lefschetz": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.LocalGL.Iwahori.HeckeCounts": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.PadicHodge.Comparison.CrystallineLimit": (
        ("HasUniqueDiv", "IsAddTorsionFree", 1),),
    "Lib.PadicComparison.Crystalline.TestGenericFibre": (
        ("HasUniqueDiv", "IsAddTorsionFree", 1),),
    "Lib.PadicComparison.Crystalline.PeriodLifting": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.General.LinearAlgebra.Base": (
        ("IsAffineAddMonoid.toHasUniqueDiv", "IsAffineAddMonoid.toIsAddTorsionFree", 1),
        ("IsAffineAddMonoid.toIsAddFG", "IsAffineAddMonoid.toFG", 1)),
    "Lib.General.Groups.ResidualIrreducibility": (
        ("linearIndependent_col_iff_isUnit", "linearIndependent_cols_iff_isUnit", 1),),
    "Lib.General.LinearAlgebra.ValuedMatrix": (
        ("linearIndependent_col_iff_isUnit", "linearIndependent_cols_iff_isUnit", 1),),
    "Lib.General.LinearAlgebra.SmoothMatrices": (
        ("IsConcreteLE.not_le_iff_exists", "SetLike.not_le_iff_exists", 1),),
    "Lib.PadicHodge.Crystalline.NonUnitalUnits": (
        ("linearIndependent_col_iff_isUnit", "linearIndependent_cols_iff_isUnit", 1),),
    "Lib.Cohomology.PointClass.GaloisRep": (
        ("baseChange_eq_lTensor", "baseChange_eq_ltensor", 1),),
    "Lib.Shimura.IntegralModel.NeatLevel": (
        ("isIntegral_ratCast_iff", "IsIntegral.ratCast_iff", 1),
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1)),
    "Lib.SiegelWeil.Formula.ZeroTermHeight": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "Lib.Weil.Construction.FiniteMultiplier": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 2),),
    "Lib.Weil.Unramified.SphericalHecke": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "New.Filling.GlobalSieve": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "New.Lift.FewLowJumps": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "New.Selmer.TwistTheorem": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 1),),
    "New.TwistedHecke.ElementaryDivisors": (
        ("IsConcreteLE.le_iff", "SetLike.le_def", 2),),
}
# The old valuation API takes a homomorphism and separate monotonicity proof;
# the source bundles them. The old indicator lemma takes MeasurableSet, which
# is exactly the existing hs hypothesis at the sole retained use.
# The old rational-integrality lemma orients its witness equality as x = q.
SOURCE_APPLICATION_COMPATIBILITY: dict[str, tuple[tuple[str, str, int], ...]] = {
    "Lib.Shimura.ThetaNormality.NormalGeneration": (
        (".map ⟨g, k.monotone⟩ (valuation ℂ)", ".map g k.monotone (valuation ℂ)", 1),
        ("isEquiv_map_self_of_strictMono ⟨g, k.monotone⟩ k.injective",
         "isEquiv_map_self_of_strictMono g k", 1)),
    "New.RealPlace.BandLimits": (
        ("memLp_indicator_iff_restrict hs.nullMeasurableSet",
         "memLp_indicator_iff_restrict hs", 1),),
    "Lib.Weil.Construction.GaussSumSign": (
        (".exists_int_iff_exists_rat.1 ⟨_, E.symm⟩",
         ".exists_int_iff_exists_rat.1 ⟨_, E⟩", 1),),
}
# d13's valuation_liesOver uses ramificationIdx', while the source version
# uses ramificationIdx. Apply the old theorem and its proved index equality;
# the surrounding theorem statement and its existential witness are unchanged.
SOURCE_PROOF_COMPATIBILITY: dict[str, tuple[tuple[str, str, int], ...]] = {
    "Lib.Adelic.Adeles.CoprimeValuation": (
        ("by simp [valuation_liesOver L]; tauto",
         "by\n                intro a\n"
         "                simpa [RingHom.algebraMap_toAlgebra,\n"
         "                  Ideal.ramificationIdx'_eq_ramificationIdx u.1 w.1 u.ne_bot]\n"
         "                  using (valuation_liesOver L u w a).symm", 1),),
    "Lib.ClassField.Places.AdeleNorm": (
        ("rw [coeIdeal_span_singleton, ← map_mul, inv_mul_eq_div]",
         "rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, inv_mul_eq_div]", 1),),
    "Lib.Cohomology.Hodge.DepthVanishing": (
        ("show {r | r ∈ _} = X '' castAdd d '' {j | j < i} by\n"
         "    grind [List.mem_take_iff_getElem]",
         "show {r | r ∈ _} = X '' castAdd d '' {j | j < i} by\n"
         "    ext r\n"
         "    simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_take_iff_getElem,\n"
         "      List.length_ofFn, List.getElem_ofFn, Function.comp_apply]\n"
         "    constructor\n"
         "    · rintro ⟨j, hj, rfl⟩\n"
         "      exact ⟨_, ⟨⟨j, (Nat.lt_min.mp hj).2⟩, (Nat.lt_min.mp hj).1, rfl⟩, rfl⟩\n"
         "    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩\n"
         "      exact ⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩, rfl⟩", 1),),
    "Lib.Cohomology.ProjectiveLine.NormalizationPullback": (
        ("    simp [multihomIdeal, ← MvPolynomial.eval₂_eq', testUnitLocus]\n"
         "  exact ψ.1.hom.map_one",
         "    simp [multihomIdeal, ← MvPolynomial.eval₂_eq', testUnitLocus]", 1),),
    "Lib.ClassField.HeckeL.HeckeContinuation": (
        ("(eventually_nhdsWithin_iff.2 (by grind))",
         "(eventually_nhdsWithin_iff.2 "
         "(e.mono fun s hs hs1 ↦ (hs hs1).trans (A hs1).1))", 1),
        ("  simp_all [le_iff_eq_or_lt, or_imp, eulerProd, extendFrom_eq _ T, l.self_of_nhds],",
         "  intro hm s hs\n"
         "  rcases hs.eq_or_lt with h1 | hs\n"
         "  · subst s\n"
         "    have hvalue : eulerProd (heckeCoeff ψ S) 1 = F 1 :=\n"
         "      extendFrom_eq (by simp) T\n"
         "    rw [hvalue, l.self_of_nhds, hm]\n"
         "    simpa using k\n"
         "  · rw [(A hs).1]\n"
         "    exact Complex.exp_ne_zero _,", 1)),
    "Lib.LocalGL.Green.CuspidalInnerProduct": (
        ("simp [MulChar.ext_iff, thetaChar_mul T Finite.one_lt_card]",
         "simp [MulChar.ext_iff, thetaChar_mul T Finite.one_lt_card]\n"
         "    exact fun _ _ _ ↦ rfl", 1),),
    "Lib.GaloisRep.Main.SphericalAllRanks": (
        ("  grind [PolyKillsAt, IsKilledBy, eval₂_add, Polynomial.map_add, K 0 a, K 1 b]",
         "  have h0 := K 0 a\n"
         "  have h1 := K 1 b\n"
         "  rw [show P * (a * R 0 w) + P * (b * R 1 w) =\n"
         "      P * R 0 w * a + P * R 1 w * b by ring, Polynomial.map_add]\n"
         "  constructor\n"
         "  · intro hℓ\n"
         "    rw [Polynomial.aeval_add, h0.1 hℓ, h1.1 hℓ, add_zero]\n"
         "  · intro L hs k hk\n"
         "    have k0 := h0.2 hk\n"
         "    have k1 := h1.2 hk\n"
         "    exact ⟨k0.1, by rw [Polynomial.eval₂_add, k0.2, k1.2, add_zero]⟩", 1),),
    "Lib.SiegelWeil.OneVector.OneVector": (
        ("  let P z := (∏ v, dcomp @G (fst z) v) * F z.2\n"
         "  have e := IsAddFundamentalDomain.mk' (μ := volume.prod volume)",
         "  let P z := (∏ v, dcomp @G (fst z) v) * F z.2\n"
         "  letI : SecondCountableTopology (selfAdjoint (𝔸f E)) :=\n"
         "    TopologicalSpace.Subtype.secondCountableTopology _\n"
         "  letI := MeasureTheory.Measure.prod.instIsAddHaarMeasure\n"
         "    (volume : Measure (InfinitePlace E → ℝ))\n"
         "    (volume : Measure (selfAdjoint (𝔸f E)))\n"
         "  letI : MeasurableConstVAdd ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))\n"
         "      ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) := by\n"
         "    constructor\n"
         "    intro c\n"
         "    change Measurable (fun x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) => c + x)\n"
         "    exact measurable_const_add c\n"
         "  letI : MeasurableConstVAdd ι.range\n"
         "      ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) := by\n"
         "    constructor\n"
         "    intro c\n"
         "    change Measurable (fun x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) =>\n"
         "      (c : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) + x)\n"
         "    exact measurable_const_add (c : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))\n"
         "  letI : VAddInvariantMeasure ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))\n"
         "      ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) (volume.prod volume) := by\n"
         "    constructor\n"
         "    intro c t _ht\n"
         "    change (volume.prod volume)\n"
         "      ((fun x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) => c + x) ⁻¹' t) =\n"
         "      (volume.prod volume) t\n"
         "    exact measure_preimage_add (volume.prod volume) c t\n"
         "  letI : VAddInvariantMeasure ι.range\n"
         "      ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) (volume.prod volume) := by\n"
         "    constructor\n"
         "    intro c t _ht\n"
         "    change (volume.prod volume)\n"
         "      ((fun x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) =>\n"
         "        (c : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) + x) ⁻¹' t) =\n"
         "      (volume.prod volume) t\n"
         "    exact measure_preimage_add (volume.prod volume)\n"
         "      (c : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) t\n"
         "  have e := IsAddFundamentalDomain.mk' (μ := volume.prod volume)", 1),),
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def module_path(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def imports(text: str) -> list[str]:
    # Pinned compact files have one ordinary module name per import line.
    # Fail on a different spelling instead of silently dropping a dependency.
    result = IMPORT.findall(text)
    raw = [line for line in text.splitlines()
           if re.match(r"^(?:(?:public|meta|private) )*import\s", line)]
    if len(result) != len(raw):
        raise ValueError("Unsupported import syntax in pinned source")
    return result


def lake_research_imports(data: bytes) -> bytes:
    # Existing research harnesses use one escaped, dotted module name. Lake
    # uses the corresponding hierarchical path. Only import spelling changes;
    # every native research declaration and proof body remains unchanged.
    return QUOTED_RESEARCH_IMPORT.sub(r"\1\2\3", data.decode()).encode()


def compatible_source(module: str, data: bytes) -> tuple[bytes, list[dict]]:
    edits = []
    for kind, rules in (("api_name", SOURCE_COMPATIBILITY),
                        ("api_signature", SOURCE_APPLICATION_COMPATIBILITY),
                        ("proof_fragment", SOURCE_PROOF_COMPATIBILITY)):
        for old, new, expected in rules.get(module, ()):
            actual = data.count(old.encode())
            if actual != expected:
                raise ValueError(f"Compatibility count drift: {module}: {old}: "
                                 f"expected {expected}, found {actual}")
            data = data.replace(old.encode(), new.encode())
            edits.append({"kind": kind, "old": old, "new": new,
                          "expected_count": expected, "actual_count": actual})
    return data, edits


def stage(upstream: Path, project: Path, check_only: bool, ci_ephemeral: bool) -> dict:
    upstream, project = upstream.resolve(), project.resolve()
    if project == ROOT and not check_only:
        if not (ci_ephemeral and os.environ.get("GITHUB_ACTIONS") == "true"):
            raise ValueError("Use a temporary project copy; root staging requires --ci-ephemeral in CI")
    if git(upstream, "rev-parse", "HEAD") != PIN:
        raise ValueError("Wrong compact source commit")
    source = upstream / "grh-compact/src"
    pinned = {}
    for line in git(upstream, "ls-tree", "-r", "HEAD", "--", "grh-compact/src").splitlines():
        metadata, path = line.split("\t", 1)
        pinned[path] = metadata.split()[2]

    immutable_paths = [Path("lean-toolchain"), Path("lake-manifest.json"),
                       Path("scripts/lean/NativeRHCompletion.lean")]
    immutable = {str(p): (project / p).read_bytes() for p in immutable_paths}
    if immutable["lean-toolchain"].decode().strip() != TOOLCHAIN:
        raise ValueError("This experiment must retain native Lean 4.34.1")
    manifest = json.loads(immutable["lake-manifest.json"])
    revisions = {p["name"]: p.get("rev") for p in manifest["packages"]}
    if revisions.get("mathlib") != MATHLIB or revisions.get("PrimeNumberTheoremAnd") != PNT:
        raise ValueError("Native Mathlib/PNT+ pins differ from the production pins")
    config = (project / "lakefile.lean").read_bytes()
    root = (project / "RHLean.lean").read_bytes()
    if MARKER.encode() in config:
        raise ValueError("Use a fresh project copy; the temporary port is already staged")
    if not (project / "RHLean/Analysis/AlpogeNativeBoundHandoff.lean").is_file():
        raise ValueError("The complete native source tree is required")
    native_before = {str(p.relative_to(project)): sha(p.read_bytes())
                     for p in sorted((project / "RHLean").rglob("*.lean"))}

    outputs: dict[Path, bytes] = {}
    records = {}
    pending = list(SOURCE_ROOTS)
    while pending:
        module = pending.pop()
        if module in records:
            continue
        if module in FORBIDDEN:
            raise ValueError(f"Forbidden source module in import closure: {module}")
        rel = module_path(module)
        data = (source / rel).read_bytes()
        tree_path = str(Path("grh-compact/src") / rel)
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if pinned.get(tree_path) != blob:
            raise ValueError(f"Source bytes differ from the pinned Git object: {tree_path}")
        deps = imports(data.decode())
        adapted, edits = compatible_source(module, data)
        staged = COMPATIBILITY_NOTICE.encode() + adapted if edits else adapted
        if imports(staged.decode()) != deps:
            raise ValueError(f"Compatibility edits changed imports: {module}")
        for dep in deps:
            if dep.startswith(("Lib.", "New.")) or dep in FORBIDDEN:
                pending.append(dep)
            elif dep.split(".")[0] not in {"Mathlib", "Lean", "Batteries", "Init"}:
                raise ValueError(f"Unexpected source dependency: {module} -> {dep}")
        target = VENDOR / rel
        outputs[target] = staged
        records[module] = {"source": tree_path, "target": str(target), "git_blob": blob,
                           "source_sha256": sha(data), "compatibility_sha256": sha(adapted),
                           "staged_sha256": sha(staged), "modification_notice": bool(edits),
                           "bytes": len(data), "staged_bytes": len(staged), "imports": deps,
                           "compatibility_edits": edits}
    rule_modules = (SOURCE_COMPATIBILITY.keys() | SOURCE_APPLICATION_COMPATIBILITY.keys()
                    | SOURCE_PROOF_COMPATIBILITY.keys())
    missing_rules = rule_modules - records.keys()
    if missing_rules:
        raise ValueError(f"Compatibility modules absent from closure: {sorted(missing_rules)}")

    template_records = {}
    for module, template in [(m, m) for m in HELPERS] + list(NATIVE.items()):
        path = ROOT / "scripts/alpoge_forward_height" / (template + ".lean.in")
        source_data = path.read_bytes()
        data = lake_research_imports(source_data)
        if "SourceForwardHeightReturn" in imports(data.decode()):
            raise ValueError("A terminal auxiliary return must not be imported")
        target = module_path(module)
        if module in HELPERS:
            target = VENDOR / target
        outputs[target] = data
        template_records[module] = {"source": str(path.relative_to(ROOT)), "target": str(target),
                                    "source_sha256": sha(source_data), "staged_sha256": sha(data),
                                    "research_import_normalization": data != source_data}

    # Put the already proved Mertens converse in this same production
    # environment. Preserve the original research files; record the exact
    # source and staged hashes for the import-spelling-only copies.
    research_records = {}
    pending = list(RESEARCH_ROOTS)
    while pending:
        module = pending.pop()
        if module in research_records:
            continue
        if not module.startswith("research."):
            raise ValueError(f"Unexpected native research module: {module}")
        rel = module_path(module)
        source_data = (ROOT / rel).read_bytes()
        if (project / rel).read_bytes() != source_data:
            raise ValueError(f"Native research source differs from this checkout: {rel}")
        data = lake_research_imports(source_data)
        deps = imports(data.decode())
        for dep in deps:
            if dep.startswith("research."):
                pending.append(dep)
            elif dep.startswith("RHLean."):
                if not (project / module_path(dep)).is_file():
                    raise ValueError(f"Missing unchanged native research dependency: {dep}")
            elif dep.split(".")[0] not in {
                "Mathlib", "Lean", "Batteries", "Init", "PrimeNumberTheoremAnd"
            }:
                raise ValueError(f"Unexpected native research dependency: {module} -> {dep}")
        target = VENDOR / rel
        outputs[target] = data
        research_records[module] = {
            "source": str(rel), "target": str(target),
            "source_sha256": sha(source_data), "staged_sha256": sha(data),
            "research_import_normalization": data != source_data, "imports": deps,
        }
    for module, record in template_records.items():
        for dep in imports(outputs[Path(record["target"])].decode()):
            if dep.startswith("research.") and dep not in research_records:
                raise ValueError(f"Unstaged native research dependency: {module} -> {dep}")

    provenance = {}
    for name in ("LICENSE", "grh-compact/NOTICE", "grh-compact/ATTRIBUTION.md"):
        data = (upstream / name).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if git(upstream, "rev-parse", f"{PIN}:{name}") != blob:
            raise ValueError(f"Provenance bytes differ from the pinned Git object: {name}")
        target = VENDOR / Path(name).name
        outputs[target] = data
        provenance[name] = {"source": name, "target": str(target), "git_blob": blob,
                            "source_sha256": sha(data), "staged_sha256": sha(data),
                            "bytes": len(data)}
    options = """  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]
"""
    addition = "\n" + MARKER + "\n"
    for name in ("Lib", "New", *HELPERS, "research"):
        if re.search(r"^lean_lib\s+(?:«)?" + re.escape(name) + r"(?:»)?\s", config.decode(), re.M):
            raise ValueError(f"Native Lake library already uses reserved source name {name}")
        addition += f'lean_lib {name} where\n  srcDir := "{VENDOR}"\n'
        if name in {"Lib", "New", "research"}:
            addition += f"  globs := #[.submodules `{name}]\n"
        if name == "research":
            addition += options.replace("⟨`autoImplicit, false⟩", "⟨`autoImplicit, true⟩").replace(
                "⟨`relaxedAutoImplicit, false⟩", "⟨`relaxedAutoImplicit, true⟩") + "\n"
        else:
            addition += options + "\n"
    addition += "-- END PINNED NONTERMINAL ARITHMETIC SOURCE\n"
    new_config = config + addition.encode()
    original_imports = imports(root.decode())
    if any(line.strip() and not line.startswith("import ") for line in root.decode().splitlines()):
        raise ValueError("The native root must remain its original import-only manifest")
    new_imports = sorted(set(original_imports) | set(NATIVE))
    new_root = "".join(f"import {module}\n" for module in new_imports).encode()

    # Refuse to overwrite any differently sourced native or vendor module.
    for rel, data in outputs.items():
        target = project / rel
        if target.exists() and target.read_bytes() != data:
            raise ValueError(f"Refusing to overwrite different source bytes: {rel}")
    result = {
        "scope": "temporary native 4.34.1 source-port experiment; not production acceptance",
        "upstream_commit": PIN, "native_toolchain": TOOLCHAIN,
        "native_mathlib": MATHLIB, "native_pnt": PNT,
        "source_roots": list(SOURCE_ROOTS), "source_module_count": len(records),
        "source_bytes": sum(r["bytes"] for r in records.values()),
        "staged_source_bytes": sum(r["staged_bytes"] for r in records.values()),
        "compatibility_module_count": sum(bool(r["compatibility_edits"])
                                          for r in records.values()),
        "compatibility_replacement_count": sum(e["actual_count"] for r in records.values()
                                                for e in r["compatibility_edits"]),
        "source_prefix_counts": {p: sum(m.startswith(p + ".") for m in records)
                                 for p in ("Lib", "New")},
        "source_modules": dict(sorted(records.items())),
        "compatibility_notice": {"text": COMPATIBILITY_NOTICE,
                                 "sha256": sha(COMPATIBILITY_NOTICE.encode())},
        "provenance": provenance,
        "templates": dict(sorted(template_records.items())),
        "native_research_roots": list(RESEARCH_ROOTS),
        "native_research_modules": dict(sorted(research_records.items())),
        "native_original_modules": native_before,
        "unchanged_files": {p: sha(data) for p, data in immutable.items()},
        "project_changes": {
            "lakefile.lean": {"source_sha256": sha(config), "staged_sha256": sha(new_config),
                              "change": "append source libraries only"},
            "RHLean.lean": {"source_sha256": sha(root), "staged_sha256": sha(new_root),
                            "change": "sorted original imports plus the new native modules",
                            "original_imports_retained": set(original_imports) <= set(new_imports)}},
    }
    if not check_only:
        for rel, data in outputs.items():
            target = project / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        (project / "lakefile.lean").write_bytes(new_config)
        (project / "RHLean.lean").write_bytes(new_root)
        for path, digest in native_before.items():
            if sha((project / path).read_bytes()) != digest:
                raise ValueError(f"Original native module changed: {path}")
        for path, data in immutable.items():
            if (project / path).read_bytes() != data:
                raise ValueError(f"Protected native file changed: {path}")
        (project / "native-source-port-manifest.json").write_text(
            json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path,
                        help="exact pinned grh-lean repository checkout")
    parser.add_argument("--project", required=True, type=Path,
                        help="temporary complete native project copy")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--ci-ephemeral", action="store_true")
    args = parser.parse_args()
    result = stage(args.upstream, args.project, args.check_only, args.ci_ephemeral)
    print(json.dumps({"check_only": args.check_only,
                      "source_module_count": result["source_module_count"],
                      "source_prefix_counts": result["source_prefix_counts"],
                      "source_bytes": result["source_bytes"],
                      "staged_source_bytes": result["staged_source_bytes"],
                      "compatibility_module_count": result["compatibility_module_count"],
                      "compatibility_replacement_count": result["compatibility_replacement_count"],
                      "preserved_native_modules": len(result["native_original_modules"]),
                      "template_count": len(result["templates"]),
                      "native_research_module_count": len(result["native_research_modules"]),
                      "target": COMPLETION}, sort_keys=True))


if __name__ == "__main__":
    main()
