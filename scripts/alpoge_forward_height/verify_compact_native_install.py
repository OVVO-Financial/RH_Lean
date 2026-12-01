#!/usr/bin/env python3
"""Verify a committed compact-source installation by exact regeneration.

The committed native-source-port-manifest.json is the baseline receipt for
the original native sources and pre-install configuration. The stager from
this checkout is the trusted transformation; it authenticates the upstream
source bytes against the pinned Git objects again. Templates and original
research sources must match this checkout as required by that unchanged
stager. This verifies source identity, not Lean compilation or acceptance.

Only a temporary reconstruction is written. The installed project, upstream
checkout, original sources, and staging implementation are never modified.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path, PurePosixPath

import stage_compact_native_port as stager


MANIFEST = Path("native-source-port-manifest.json")
IMMUTABLE = {
    "lean-toolchain", "lake-manifest.json", "scripts/lean/NativeRHCompletion.lean",
}
END_MARKER = b"-- END PINNED NONTERMINAL ARITHMETIC SOURCE\n"
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def relative_path(value: object, label: str) -> Path:
    if not isinstance(value, str) or not value or "\\" in value:
        raise ValueError(f"Invalid relative path in {label}")
    path = PurePosixPath(value)
    if (not path.parts or path.is_absolute() or path.as_posix() != value
            or any(part in {".", ".."} for part in path.parts)):
        raise ValueError(f"Noncanonical or escaping path in {label}: {value}")
    return Path(*path.parts)


def regular_bytes(project: Path, rel: Path) -> bytes:
    current = project
    for part in rel.parts:
        current /= part
        if current.is_symlink():
            raise ValueError(f"Symlink is not an installed source: {rel}")
    if not current.is_file():
        raise ValueError(f"Missing regular installed file: {rel}")
    return current.read_bytes()


def files_below(project: Path, rel: Path) -> set[Path]:
    directory = project / rel
    current = project
    for part in rel.parts:
        current /= part
        if current.is_symlink():
            raise ValueError(f"Symlink is not an installed source directory: {rel}")
    if not directory.is_dir():
        raise ValueError(f"Missing installed source directory: {rel}")
    def walk_error(error: OSError) -> None:
        raise error

    result = set()
    for parent, directories, files in os.walk(directory, followlinks=False, onerror=walk_error):
        for name in directories:
            child = Path(parent) / name
            if child.is_symlink():
                raise ValueError(f"Symlink in installed source tree: {child.relative_to(project)}")
        for name in files:
            child = Path(parent) / name
            if child.is_symlink() or not child.is_file():
                raise ValueError(f"Nonregular installed source: {child.relative_to(project)}")
            result.add(child.relative_to(project))
    return result


def object_without_duplicates(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate manifest key: {key}")
        result[key] = value
    return result


def mapping(value: object, label: str) -> dict:
    if not isinstance(value, dict):
        raise ValueError(f"Expected a manifest object: {label}")
    return value


def digest(value: object, label: str) -> str:
    if not isinstance(value, str) or SHA256.fullmatch(value) is None:
        raise ValueError(f"Invalid SHA256 in {label}")
    return value


def checked_bytes(project: Path, rel: Path, expected: object) -> bytes:
    expected = digest(expected, str(rel))
    data = regular_bytes(project, rel)
    if sha(data) != expected:
        raise ValueError(f"Installed file differs from its recorded SHA256: {rel}")
    return data


def write_copy(project: Path, rel: Path, data: bytes) -> None:
    target = project / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)


def restore_config(data: bytes, expected: object) -> bytes:
    begin = stager.MARKER.encode()
    separator = b"\n" + begin + b"\n"
    if (data.count(begin) != 1 or data.count(END_MARKER.rstrip(b"\n")) != 1
            or not data.endswith(END_MARKER) or separator not in data):
        raise ValueError("Lake configuration lacks one complete final source-install block")
    original, _block = data.split(separator, 1)
    if sha(original) != digest(expected, "lakefile.lean source_sha256"):
        raise ValueError("Removing the appended block does not recover the original Lake configuration")
    # The replay below verifies every byte inside the removed block as well.
    return original


def restore_root(data: bytes, expected: object, native: set[Path]) -> bytes:
    added = {f"import {module}\n".encode() for module in stager.NATIVE}
    lines = data.splitlines(keepends=True)
    if any(lines.count(line) != 1 for line in added):
        raise ValueError("Native root must contain each installed native import exactly once")
    original = b"".join(line for line in lines if line not in added)
    if sha(original) != digest(expected, "RHLean.lean source_sha256"):
        raise ValueError("Removing only the installed imports does not recover the original native root")
    modules = sorted(".".join(path.with_suffix("").parts) for path in native)
    canonical = "".join(f"import {module}\n" for module in modules).encode()
    if original != canonical:
        raise ValueError("Original root does not import exactly the recorded native modules, sorted")
    return original


def first_difference(expected: object, actual: object, path: str = "manifest") -> str:
    if type(expected) is not type(actual):
        return path + " (value type)"
    if isinstance(expected, dict):
        if expected.keys() != actual.keys():
            return path + " (keys)"
        for key in sorted(expected):
            if expected[key] != actual[key]:
                return first_difference(expected[key], actual[key], path + "." + key)
    elif isinstance(expected, list):
        if len(expected) != len(actual):
            return path + " (length)"
        for index, (left, right) in enumerate(zip(expected, actual)):
            if left != right:
                return first_difference(left, right, f"{path}[{index}]")
    return path


def same_paths(actual: set[Path], expected: set[Path], label: str) -> None:
    if actual != expected:
        missing = sorted(str(p) for p in expected - actual)
        extra = sorted(str(p) for p in actual - expected)
        raise ValueError(f"{label} differs: missing={missing[:8]}, extra={extra[:8]}")


def verify(upstream: Path, project: Path) -> dict:
    upstream, project = upstream.resolve(strict=True), project.resolve(strict=True)
    raw_manifest = regular_bytes(project, MANIFEST)
    receipt = mapping(json.loads(raw_manifest, object_pairs_hook=object_without_duplicates),
                      str(MANIFEST))
    changes = mapping(receipt.get("project_changes"), "project_changes")
    same_paths({relative_path(p, "project_changes") for p in changes},
               {Path("lakefile.lean"), Path("RHLean.lean")}, "Recorded project changes")
    protected = mapping(receipt.get("unchanged_files"), "unchanged_files")
    if set(protected) != IMMUTABLE:
        raise ValueError("The immutable-file set differs from the staging contract")
    originals = mapping(receipt.get("native_original_modules"), "native_original_modules")
    native = {relative_path(p, "native_original_modules") for p in originals}
    if not native or any(p.parts[0] != "RHLean" or p.suffix != ".lean" for p in native):
        raise ValueError("The original native-module inventory is invalid")
    additions = {stager.module_path(module) for module in stager.NATIVE}
    if native & additions:
        raise ValueError("Installed native additions occur in the original-module inventory")
    same_paths({p for p in files_below(project, Path("RHLean")) if p.suffix == ".lean"},
               native | additions, "Installed native source inventory")

    # These are the only pre-install files copied to the temporary project.
    before = {}
    for path, expected in {**originals, **protected}.items():
        rel = relative_path(path, "pre-install input")
        before[rel] = checked_bytes(project, rel, expected)
    research = mapping(receipt.get("native_research_modules"), "native_research_modules")
    for module, value in research.items():
        record = mapping(value, f"native_research_modules.{module}")
        rel = relative_path(record.get("source"), f"research source {module}")
        if (not module.startswith("research.") or rel != stager.module_path(module)
                or rel.parts[0] != "research" or rel.suffix != ".lean"):
            raise ValueError(f"Invalid original research source: {module}")
        before[rel] = checked_bytes(project, rel, record.get("source_sha256"))
    installed_config = regular_bytes(project, Path("lakefile.lean"))
    installed_root = regular_bytes(project, Path("RHLean.lean"))
    config_record = mapping(changes["lakefile.lean"], "project_changes.lakefile.lean")
    root_record = mapping(changes["RHLean.lean"], "project_changes.RHLean.lean")
    before[Path("lakefile.lean")] = restore_config(installed_config, config_record.get("source_sha256"))
    before[Path("RHLean.lean")] = restore_root(installed_root, root_record.get("source_sha256"), native)

    with tempfile.TemporaryDirectory(prefix="rhlean-native-install-") as directory:
        reconstructed = Path(directory)
        for rel, data in before.items():
            write_copy(reconstructed, rel, data)
        # No mutation of stager.ROOT or its installed-project refusal. The
        # original function reauthenticates the upstream Git objects, pins,
        # compatibility counts, templates, and original research sources.
        generated = stager.stage(upstream, reconstructed, check_only=False, ci_ephemeral=False)
        if generated != receipt:
            raise ValueError("Installed manifest differs from exact regeneration at "
                             + first_difference(generated, receipt))
        if regular_bytes(reconstructed, MANIFEST) != raw_manifest:
            raise ValueError("Installed manifest is not the exact canonical staging manifest")

        targets = set()
        checked_outputs = {MANIFEST: sha(raw_manifest)}
        for category in ("source_modules", "templates", "native_research_modules", "provenance"):
            for record in generated[category].values():
                rel = relative_path(record["target"], f"generated {category} target")
                if rel in targets:
                    raise ValueError(f"Duplicate regenerated output path: {rel}")
                targets.add(rel)
                expected = regular_bytes(reconstructed, rel)
                if sha(expected) != record["staged_sha256"]:
                    raise ValueError(f"Regenerated output disagrees with its manifest: {rel}")
                if regular_bytes(project, rel) != expected:
                    raise ValueError(f"Installed output differs from exact regeneration: {rel}")
                checked_outputs[rel] = record["staged_sha256"]
        vendor_targets = {p for p in targets if p.is_relative_to(stager.VENDOR)}
        same_paths(targets - vendor_targets, additions, "Regenerated native additions")
        same_paths(files_below(project, stager.VENDOR), vendor_targets, "Installed vendor tree")
        for rel in (Path("lakefile.lean"), Path("RHLean.lean")):
            expected = regular_bytes(reconstructed, rel)
            if regular_bytes(project, rel) != expected:
                raise ValueError(f"Installed project configuration differs from exact regeneration: {rel}")
            checked_outputs[rel] = sha(expected)

    # Refuse a verification receipt over changing installed inputs.
    for rel, data in before.items():
        if rel in {Path("lakefile.lean"), Path("RHLean.lean")}:
            continue
        if regular_bytes(project, rel) != data:
            raise ValueError(f"Original installed input changed during verification: {rel}")
    for rel, expected in checked_outputs.items():
        if sha(regular_bytes(project, rel)) != expected:
            raise ValueError(f"Installed output changed during verification: {rel}")
    same_paths(files_below(project, stager.VENDOR), vendor_targets, "Final installed vendor tree")
    same_paths({p for p in files_below(project, Path("RHLean")) if p.suffix == ".lean"},
               native | additions, "Final installed native source inventory")
    if stager.git(upstream, "rev-parse", "HEAD") != stager.PIN:
        raise ValueError("Upstream revision changed during verification")
    return {
        "status": "COMPACT_NATIVE_INSTALL_VERIFIED",
        "upstream_commit": stager.PIN,
        "source_modules": len(generated["source_modules"]),
        "templates": len(generated["templates"]),
        "research_modules": len(research),
        "provenance_files": len(generated["provenance"]),
        "original_native_modules": len(native),
        "verified_outputs": len(targets),
        "manifest_sha256": sha(raw_manifest),
        "lean_executed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path,
                        help="exact pinned compact-source Git checkout")
    parser.add_argument("--project", required=True, type=Path,
                        help="installed native project containing the canonical staging manifest")
    args = parser.parse_args()
    try:
        report = verify(args.upstream, args.project)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Compact native installation verification failed: {exc}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
