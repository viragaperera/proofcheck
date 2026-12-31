"""Integration tests verifying all bundled mathematical proof suites."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from proofcheck.services.checker import check_proofs
from proofcheck.services.parser import parse_document

EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


def _copy_example(tmp_path: Path, name: str, header_ext: str) -> Path:
    tex_dst = tmp_path / f"{name}.tex"
    hdr_dst = tmp_path / f"{name}{header_ext}"
    shutil.copy2(EXAMPLES_DIR / f"{name}.tex", tex_dst)
    shutil.copy2(EXAMPLES_DIR / f"{name}{header_ext}", hdr_dst)
    return tex_dst


@pytest.mark.parametrize(
    ("name", "header_ext", "expected_proofs", "expected_derivations"),
    [
        ("divides", ".tdf", 1, 0),
        ("indnum", ".ldf", 9, 0),
        ("lukasiewicz", ".ldf", 46, 3),
        ("cantor", ".ldf", 70, 0),
        ("hilbert", ".ldf", 40, 0),
    ],
)
def test_bundled_proof_suite(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    name: str,
    header_ext: str,
    expected_proofs: int,
    expected_derivations: int,
) -> None:
    """Every bundled example suite should auto-parse and verify 100% of its proofs."""
    monkeypatch.setenv("PROOFCHECK_CACHE_DIR", str(tmp_path / "cache"))
    tex_path = _copy_example(tmp_path, name, header_ext)

    summary = check_proofs(tex_path)
    assert summary.all_passed, f"Failed refs in {name}: {[r.ref for r in summary.failed]}"
    assert summary.proofs_checked == expected_proofs
    assert summary.derivations_checked == expected_derivations


def test_single_theorem_check_and_expression_parse(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PROOFCHECK_CACHE_DIR", str(tmp_path / "cache"))
    tex_path = _copy_example(tmp_path, "divides", ".tdf")

    summary = check_proofs(tex_path, target="1.2")
    assert summary.single_target is True
    assert summary.all_passed is True
    assert "Proof checked." in summary.results[0].output

    expr_res = parse_document(tex_path, expression=r"(a \divides b)")
    assert expr_res.expression_tree is not None
    assert len(expr_res.expression_tree) > 0
