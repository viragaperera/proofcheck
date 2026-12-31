"""Path resolution for ProofCheck documents, headers, rule libraries, and caches."""

from __future__ import annotations

import os
import shutil
import subprocess
from collections.abc import Iterable
from contextvars import ContextVar
from importlib import resources
from pathlib import Path

_extra_search_dirs: ContextVar[tuple[Path, ...]] = ContextVar(
    "proofcheck_extra_search_dirs", default=()
)


def set_search_dirs(dirs: Iterable[Path | str]) -> None:
    """Set additional directories to search when resolving TeX/DFS files."""
    _extra_search_dirs.set(tuple(Path(d) for d in dirs))


def get_search_dirs() -> tuple[Path, ...]:
    """Return currently configured extra search directories."""
    return _extra_search_dirs.get()


def get_cache_dir() -> Path:
    """Return the writable cache directory for compiled `.dfs` library files."""
    env_cache = os.environ.get("PROOFCHECK_CACHE_DIR")
    if env_cache:
        cache_dir = Path(env_cache).expanduser()
    else:
        xdg_cache = os.environ.get("XDG_CACHE_HOME")
        base = Path(xdg_cache).expanduser() if xdg_cache else Path.home() / ".cache"
        cache_dir = base / "proofcheck"
    cache_dir.mkdir(parents=True, exist_ok=True)
    return cache_dir


def get_bundled_root() -> Path:
    """Return the filesystem path to the bundled `data` directory."""
    return Path(str(resources.files("proofcheck").joinpath("data")))


def get_bundled_tex_dirs() -> tuple[Path, Path]:
    """Return the bundled TeX `include` and `lib` directories."""
    root = get_bundled_root()
    return root / "tex" / "include", root / "tex" / "lib"


def get_bundled_fonts_dir() -> Path:
    """Return the bundled Metafont directory."""
    return get_bundled_root() / "fonts"


def _configured_user_dirs() -> list[Path]:
    """Read optional user search directories from `PROOFCHECK_PATH` and `~/.proofcheck`."""
    dirs: list[Path] = []
    env_path = os.environ.get("PROOFCHECK_PATH")
    if env_path:
        for entry in env_path.split(os.pathsep):
            if entry.strip():
                p = Path(entry.strip()).expanduser()
                if p.is_dir():
                    dirs.append(p)

    config_file = Path.home() / ".proofcheck"
    if config_file.is_file():
        with config_file.open(encoding="utf-8") as fh:
            for line in fh:
                stripped = line.strip()
                if stripped and not stripped.startswith("#"):
                    p = Path(stripped).expanduser()
                    if p.is_dir():
                        dirs.append(p)
                    break
    return dirs


def _kpsewhich(filename: str) -> Path | None:
    """Query TeX's `kpsewhich` if installed, returning the resolved Path or None."""
    kpse = shutil.which("kpsewhich")
    if not kpse:
        return None
    try:
        proc = subprocess.run(
            [kpse, filename],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    result = proc.stdout.strip()
    if result:
        candidate = Path(result)
        if candidate.is_file():
            return candidate
    return None


def resolve_path(filename: str | Path, extra_dirs: Iterable[Path | str] = ()) -> Path | None:
    """Locate a ProofCheck `.tex`, `.tdf`, `.ldf`, or `.dfs` file.

    Search order:
    1. Direct path / current working directory
    2. Explicit `extra_dirs` and active context search directories
    3. User-configured directories (`PROOFCHECK_PATH` env var, `~/.proofcheck`)
    4. User cache directory (for compiled `.dfs` files)
    5. TeX `kpsewhich` (if TeX Live / MiKTeX is installed)
    6. Bundled ProofCheck `data/tex/include` and `data/tex/lib`
    """
    path = Path(filename)
    if path.is_file():
        return path

    name = str(filename)
    search_dirs: list[Path] = [Path(d) for d in extra_dirs]
    search_dirs.extend(_extra_search_dirs.get())
    search_dirs.extend(_configured_user_dirs())

    if name.endswith(".dfs"):
        search_dirs.append(get_cache_dir())

    for directory in search_dirs:
        candidate = directory / name
        if candidate.is_file():
            return candidate

    kpse_hit = _kpsewhich(name)
    if kpse_hit is not None:
        return kpse_hit

    for bundled_dir in get_bundled_tex_dirs():
        candidate = bundled_dir / name
        if candidate.is_file():
            return candidate

    return None


def getpath(filename: str) -> str | None:
    """Legacy string-returning wrapper around `resolve_path` for engine internals."""
    resolved = resolve_path(filename)
    return str(resolved) if resolved is not None else None


def resolve_document_stem(file_arg: str | Path) -> Path:
    """Return the document path without a `.tex` suffix (accepting with or without `.tex`)."""
    p = Path(file_arg)
    if p.suffix == ".tex":
        return p.with_suffix("")
    return p
