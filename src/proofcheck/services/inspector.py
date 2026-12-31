"""Inspection utilities for compiled `.dfs`, `.pfs`, and `.trc` files."""

from __future__ import annotations

import io
import pickle
from pathlib import Path
from typing import Any

from proofcheck.engine import synt
from proofcheck.paths import resolve_document_stem


class InspectError(Exception):
    """Raised when a compiled ProofCheck file cannot be read."""


def _load_pickle(path: Path) -> Any:
    if not path.is_file():
        raise InspectError(f"File not found: {path}")
    try:
        with path.open("rb") as fh:
            return pickle.load(fh)
    except Exception as exc:
        raise InspectError(f"Error reading file {path}: {exc}") from exc


def format_dfs(path: Path) -> str:
    """Format the contents of a `.dfs` syntax database."""
    db = _load_pickle(path)
    if len(db) < synt.MD_LEN:
        raise InspectError(f"Obsolete .dfs file (only {len(db)} entries): {path}")

    out = io.StringIO()
    print("Symbol Types:", file=out)
    for n in sorted(set(db[synt.MD_SYMTYPE].values())):
        syms = " ".join(x for x, v in db[synt.MD_SYMTYPE].items() if v == n)
        print(f"  Type {n}: {syms}", file=out)

    print("\nOperator Properties:", file=out)
    for op, props in db[synt.MD_PROPGET].items():
        for prop_name, val in props.items():
            suffix = (
                f" starting at {val}" if isinstance(val, int) and not isinstance(val, bool) else ""
            )
            print(f"  {op} has {prop_name}{suffix}", file=out)

    print("\nPrecedence:", file=out)
    for n in sorted(set(db[synt.MD_PRECED].values())):
        ops = ", ".join(f"'{x}'" for x, v in db[synt.MD_PRECED].items() if v == n)
        print(f"  Level {n}: {ops}", file=out)

    print("\nDefinienda:", file=out)
    for sym, defs in db[synt.MD_DEFS].items():
        for d in defs:
            print(f"  {sym} {d}", file=out)

    print("\nArity:", file=out)
    for n in range(10):
        syms = [x for x, v in db[synt.MD_ARITY].items() if v == n]
        if syms:
            print(f"  Arity {n}: {' '.join(syms)}", file=out)

    print(f"\nIdentity Operators: {db[synt.MD_IDOPS]}", file=out)
    print(f"Transitive Precedences: {db[synt.MD_TRPRS]}", file=out)
    print(f"Transitive Combinations: {db[synt.MD_TRMUL]}", file=out)
    print(f"\nTransitive Rules Files ({len(db[synt.MD_TRFILE])}):", file=out)
    for item in db[synt.MD_TRFILE]:
        print(f"  {item}", file=out)
    print(f"\nReduction Rules Files ({len(db[synt.MD_REDFILE])}):", file=out)
    for item in db[synt.MD_REDFILE]:
        print(f"  {item}", file=out)
    print("\nExternal Reference Abbreviations:", file=out)
    for key, val in db[synt.MD_REFD].items():
        print(f"  {key}: {val}", file=out)
    print("\nUser Symbol Definitions:", file=out)
    for key, val in db[synt.MD_MACR].items():
        print(f"  {key} = {val}", file=out)
    print(f"\nRules of Inference Files: {db[synt.MD_RFILE]}", file=out)
    print(f"Notarian Reduction Rules Files: {db[synt.MD_NREDFILE]}", file=out)
    print("\nDelimiter Matches:", file=out)
    for key, val in db[synt.MD_DLMATCH].items():
        print(f"  {key} -> {val}", file=out)
    print("\nConnector Definienda:", file=out)
    for key, defs in db[synt.MD_CTDEFS].items():
        for d in defs:
            print(f"  {key} {d}", file=out)
    print("\nParsing by Precedence:", file=out)
    for key in sorted(db[synt.MD_CTCHK].keys()):
        print(f"  {key}: {db[synt.MD_CTCHK][key]}", file=out)
    print("\nExpansion by Precedence:", file=out)
    for key in sorted(db[synt.MD_CTHNDL].keys()):
        print(f"  {key}: {db[synt.MD_CTHNDL][key]}", file=out)
    print("\nDefined Parts of Speech:", file=out)
    for key, val in db[synt.MD_PSPEECH].items():
        if isinstance(key, str):
            print(f"  {key}: {val}", file=out)
    for key in sorted(k for k in db[synt.MD_PSPEECH] if isinstance(k, int)):
        print(f"  {key}: {db[synt.MD_PSPEECH][key]}", file=out)
    return out.getvalue()


def format_pfs(path: Path) -> str:
    """Format the propositions and inference rules stored in a `.pfs` file."""
    doc = _load_pickle(path)
    out = io.StringIO()
    if doc.propdict:
        nums = sorted(doc.propdict.keys())
        print("Propositions:", file=out)
        print("  " + ", ".join(nums), file=out)
    if doc.infruledict:
        nums = sorted(doc.infruledict.keys())
        print("\nInference Rules:", file=out)
        print("  " + ", ".join(str(n) for n in nums), file=out)
    return out.getvalue()


def format_trc(path: Path) -> str:
    """Format the tracer entries stored in a `.trc` file."""
    tracers = _load_pickle(path)
    out = io.StringIO()
    for key in sorted(tracers.keys(), key=lambda x: x[1]):
        print(f"Tracer {key}: {tracers[key]}", file=out)
    return out.getvalue()


def inspect_file(file_arg: str | Path) -> str:
    """Inspect a `.dfs`, `.pfs`, or `.trc` file based on its extension."""
    path = Path(file_arg)
    suffix = path.suffix.lower()
    if suffix == ".dfs":
        return format_dfs(path)
    if suffix == ".pfs":
        return format_pfs(path)
    if suffix == ".trc":
        return format_trc(path)
    raise InspectError(f"Unsupported file extension '{suffix}'. Expected .dfs, .pfs, or .trc.")


def init_trace_file(file_arg: str | Path) -> Path:
    """Initialize a default relevance-logic `.trc` tracer file for a `.tex` document."""
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    if not tex_path.is_file():
        raise InspectError(f"File not found: {tex_path}")

    filename = tex_path.name
    tracers = {
        (filename, 43): ["(", 0, "|", 2, ")"],  # modus_ponens
        (filename, 116): ["(", 0, "&", 2, ")"],  # adjunction
        (filename, 45): ["(", 0, "-", 2, ")"],  # deduction_thm
        (filename, 49): [0],  # reiteration
    }
    trc_path = stem.with_suffix(".trc")
    with trc_path.open("wb") as fh:
        pickle.dump(tracers, fh)
    return trc_path
