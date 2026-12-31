"""Theorem dependency auditing service."""

from __future__ import annotations

import pickle
from dataclasses import dataclass
from pathlib import Path

from proofcheck.paths import resolve_document_stem
from proofcheck.services.parser import parse_document


class AuditError(Exception):
    """Raised when a theorem audit cannot be completed."""


@dataclass
class AuditResult:
    """Dependency graph summary for a single theorem."""

    theorem: str
    used_by: list[str]
    needs: list[str]
    external_refs: list[str]
    missing_refs: list[tuple[str, str]]


def _numerals_to_nums(ref: str) -> list[int]:
    return [int(part) for part in ref.split(".")]


def audit_theorem(
    file_arg: str | Path,
    theorem_ref: str,
    *,
    all_dependencies: bool = False,
) -> AuditResult:
    """Audit what theorems depend on `theorem_ref` and what it depends on."""
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    pfs_path = stem.with_suffix(".pfs")

    if not tex_path.is_file():
        raise AuditError(f"File not found: {tex_path}")

    if not pfs_path.is_file() or tex_path.stat().st_mtime > pfs_path.stat().st_mtime:
        parse_document(tex_path, quiet=True)

    try:
        with pfs_path.open("rb") as fh:
            doc = pickle.load(fh)
    except Exception as exc:
        raise AuditError(f"Error loading {pfs_path}: {exc}") from exc

    if theorem_ref not in doc.propdict:
        raise AuditError(f"Theorem '{theorem_ref}' not found in {tex_path.name}.")

    # Forward dependencies: theorems that depend on `theorem_ref`
    newlist = [theorem_ref]
    oldlist: list[str] = []
    while newlist:
        combined = set(oldlist) | set(newlist)
        next_layer: set[str] = set()
        for ref, proof in doc.proofdict.items():
            for p in newlist:
                if p in proof.prop_refnums and ref not in combined:
                    next_layer.add(ref)
        oldlist.extend(newlist)
        newlist = list(next_layer)
    consequences = sorted(oldlist[1:], key=_numerals_to_nums)

    # Backward dependencies: theorems that `theorem_ref` needs
    newlist = [theorem_ref]
    oldlist = []
    missing_refs: list[tuple[str, str]] = []
    while newlist:
        combined = set(oldlist) | set(newlist)
        next_layer = set()
        for p in newlist:
            proof = doc.proofdict.get(p)
            if proof is not None:
                for q in proof.prop_refnums:
                    if q not in combined:
                        if q not in doc.propdict:
                            missing_refs.append((p, q))
                            continue
                        next_layer.add(q)
        oldlist.extend(newlist)
        newlist = list(next_layer)

    basic_preds: set[str] = set()
    if all_dependencies:
        for p in oldlist:
            proof = doc.proofdict.get(p)
            if proof is not None:
                basic_preds |= proof.basic_refnums

    predecessors = sorted(oldlist[1:], key=_numerals_to_nums)
    external_refs = sorted(basic_preds, key=_numerals_to_nums)

    return AuditResult(
        theorem=theorem_ref,
        used_by=consequences,
        needs=predecessors,
        external_refs=external_refs,
        missing_refs=missing_refs,
    )
