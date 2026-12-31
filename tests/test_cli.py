"""End-to-end tests for the ProofCheck Typer CLI."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest
from typer.testing import CliRunner

from proofcheck import __version__
from proofcheck.cli import app

runner = CliRunner()
EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


def _copy_divides(tmp_path: Path) -> Path:
    tex = tmp_path / "divides.tex"
    shutil.copy2(EXAMPLES_DIR / "divides.tex", tex)
    shutil.copy2(EXAMPLES_DIR / "divides.tdf", tmp_path / "divides.tdf")
    return tex


def test_cli_version() -> None:
    result = runner.invoke(app, ["--version"])
    assert result.exit_code == 0
    assert __version__ in result.stdout


def test_cli_check_and_inspect(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("PROOFCHECK_CACHE_DIR", str(tmp_path / "cache"))
    tex = _copy_divides(tmp_path)

    res = runner.invoke(app, ["check", str(tex)])
    assert res.exit_code == 0
    assert "1.2" in res.stdout
    assert "1 proof checked" in res.stdout

    pfs = tex.with_suffix(".pfs")
    dfs = tex.with_suffix(".dfs")
    assert pfs.is_file()
    assert dfs.is_file()

    inspect_pfs = runner.invoke(app, ["inspect", str(pfs)])
    assert inspect_pfs.exit_code == 0
    assert "1.2" in inspect_pfs.stdout

    inspect_dfs = runner.invoke(app, ["inspect", str(dfs)])
    assert inspect_dfs.exit_code == 0
    assert "Symbol Types" in inspect_dfs.stdout


def test_cli_audit(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("PROOFCHECK_CACHE_DIR", str(tmp_path / "cache"))
    tex = _copy_divides(tmp_path)

    res = runner.invoke(app, ["audit", str(tex), "1.2", "--all-dependencies"])
    assert res.exit_code == 0
    assert "Audit: Theorem 1.2" in res.stdout
    assert "1.1" in res.stdout


def test_cli_init_trace_and_inspect_trc(tmp_path: Path) -> None:
    tex = _copy_divides(tmp_path)
    res = runner.invoke(app, ["init-trace", str(tex)])
    assert res.exit_code == 0
    trc = tex.with_suffix(".trc")
    assert trc.is_file()

    insp = runner.invoke(app, ["inspect", str(trc)])
    assert insp.exit_code == 0
    assert "Tracer" in insp.stdout


def test_cli_renote_and_renum(tmp_path: Path) -> None:
    tex = _copy_divides(tmp_path)
    res_renote = runner.invoke(app, ["renote", str(tex)])
    assert res_renote.exit_code == 0

    out = tmp_path / "divides_renum.tex"
    res_renum = runner.invoke(app, ["renum", str(tex), "-o", str(out)])
    assert res_renum.exit_code == 0


def test_cli_install_tex_custom_target(tmp_path: Path) -> None:
    target = tmp_path / "texmf-local"
    res = runner.invoke(app, ["install-tex", "--target", str(target)])
    assert res.exit_code == 0
    assert (target / "tex" / "proofcheck" / "lib" / "rules.tex").is_file()
    assert (target / "tex" / "proofcheck" / "include" / "common.tdf").is_file()
    assert (target / "fonts" / "source" / "public" / "morse" / "morse10.mf").is_file()
