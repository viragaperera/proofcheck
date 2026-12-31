"""Optional installer for copying bundled TeX macros, libraries, and fonts into TeX Live."""

from __future__ import annotations

import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

from proofcheck.paths import get_bundled_fonts_dir, get_bundled_tex_dirs


class TexInstallError(Exception):
    """Raised when TeX installation fails."""


@dataclass
class TexInstallResult:
    """Summary of installed TeX files."""

    texmf_dir: Path
    copied_files: int
    ran_mktexlsr: bool


def detect_texmf_local() -> Path | None:
    """Detect the local TeXMF directory via `kpsewhich`, if TeX is installed."""
    kpse = shutil.which("kpsewhich")
    if not kpse:
        return None
    proc = subprocess.run(
        [kpse, "-var-value=TEXMFLOCAL"],
        capture_output=True,
        text=True,
        check=False,
        timeout=5,
    )
    val = proc.stdout.strip()
    if val:
        candidate = Path(val)
        if candidate.exists():
            return candidate
    return None


def install_tex_files(target_dir: str | Path | None = None) -> TexInstallResult:
    """Copy bundled TeX headers, rule libraries, and Metafonts into a TeXMF tree."""
    texmf = Path(target_dir).expanduser() if target_dir else detect_texmf_local()
    if texmf is None:
        raise TexInstallError(
            "Could not detect a TeXMF directory (kpsewhich not found). "
            "Pass --target /path/to/texmf-local explicitly."
        )

    include_src, lib_src = get_bundled_tex_dirs()
    fonts_src = get_bundled_fonts_dir()

    destinations = [
        (include_src, texmf / "tex" / "proofcheck" / "include"),
        (lib_src, texmf / "tex" / "proofcheck" / "lib"),
        (fonts_src, texmf / "fonts" / "source" / "public" / "morse"),
    ]

    copied = 0
    for src_dir, dst_dir in destinations:
        dst_dir.mkdir(parents=True, exist_ok=True)
        for item in src_dir.iterdir():
            if item.is_file():
                shutil.copy2(item, dst_dir / item.name)
                copied += 1

    ran_mktexlsr = False
    mktexlsr = shutil.which("mktexlsr")
    if mktexlsr:
        proc = subprocess.run([mktexlsr], capture_output=True, text=True, check=False)
        ran_mktexlsr = proc.returncode == 0

    return TexInstallResult(texmf_dir=texmf, copied_files=copied, ran_mktexlsr=ran_mktexlsr)
