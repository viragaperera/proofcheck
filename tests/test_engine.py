"""Unit tests for core ProofCheck engine utilities."""

from __future__ import annotations

from pathlib import Path

from proofcheck.engine import pattern
from proofcheck.engine.simplify import simplify
from proofcheck.paths import resolve_document_stem, resolve_path


def test_resolve_document_stem_handles_tex_and_bare_names() -> None:
    assert resolve_document_stem("examples/divides.tex") == Path("examples/divides")
    assert resolve_document_stem("examples/divides") == Path("examples/divides")
    assert resolve_document_stem(Path("/tmp/foo.tex")) == Path("/tmp/foo")


def test_resolve_path_finds_bundled_tex_libraries() -> None:
    assert resolve_path("rules.tex") is not None
    assert resolve_path("common.tex") is not None
    assert resolve_path("common.tdf") is not None
    assert resolve_path("ancommon.tex") is not None
    assert resolve_path("nonexistent_proofcheck_file_xyz.tex") is None


def test_pattern_token_and_propnum() -> None:
    prop_match = pattern.propnum.match(r"\prop 1.2 $(a \divides b)$")
    assert prop_match is not None
    assert prop_match.group("refnum") == "1.2"

    tok = pattern.token.match(r"  \divides  ")
    assert tok is not None
    assert tok.group(2) == r"\divides"


def test_simplify_trace_expressions() -> None:
    assert simplify(["(", "set()", "|", "a", ")"]) == ["a"]
    assert simplify(["(", "a", "&", "set()", ")"]) == ["set()"]
    assert simplify(["(", "a", "|", "a", ")"]) == ["a"]
    assert simplify(["(", "a", "-", "set()", ")"]) == ["a"]
    assert simplify(["(", "set()", "-", "a", ")"]) == ["set()"]
