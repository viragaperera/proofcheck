"""Document parsing service for ProofCheck `.tex` files."""

from __future__ import annotations

import contextlib
import io
import pickle
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from proofcheck.engine import document, pattern, prop, synt
from proofcheck.paths import (
    get_bundled_root,
    get_cache_dir,
    resolve_document_stem,
    resolve_path,
    set_search_dirs,
)


class ParseError(Exception):
    """Raised when a ProofCheck document or header cannot be parsed."""


@dataclass
class ParseResult:
    """Result of parsing a ProofCheck `.tex` document or expression."""

    tex_path: Path
    dfs_path: Path | None = None
    pfs_path: Path | None = None
    trc_path: Path | None = None
    doc: document.Document | None = None
    new_definitions: int = 0
    created_dfs: bool = False
    text_output: str = ""
    expression_tree: list[Any] | None = None
    messages: list[str] = field(default_factory=list)


def _is_inside_bundled_data(path: Path) -> bool:
    try:
        path.resolve().relative_to(get_bundled_root().resolve())
        return True
    except ValueError:
        return False


def _default_dfs_output_path(tex_path: Path, dfs_output_dir: Path | None) -> Path:
    if dfs_output_dir is not None:
        return dfs_output_dir / f"{tex_path.stem}.dfs"
    if _is_inside_bundled_data(tex_path):
        return get_cache_dir() / f"{tex_path.stem}.dfs"
    return tex_path.with_suffix(".dfs")


def parse_document(
    file_arg: str | Path,
    *,
    expression: str | None = None,
    math_only: bool = False,
    quiet: bool = False,
    reset_defs: bool = False,
    strict: bool = False,
    text_mode: bool = False,
    dfs_output_dir: Path | None = None,
) -> ParseResult:
    """Parse a ProofCheck `.tex` document, auto-building any missing `.dfs` dependencies."""
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    if not tex_path.is_file():
        resolved = resolve_path(tex_path.name)
        if resolved is None:
            raise ParseError(f"File not found: {tex_path}")
        tex_path = resolved
        stem = tex_path.with_suffix("")

    doc_dir = tex_path.parent
    set_search_dirs([doc_dir])

    dfs_filename = f"{tex_path.stem}.dfs"
    existing_dfs = resolve_path(dfs_filename, extra_dirs=[doc_dir])

    new_dfs = False
    rebuild_mathdb = reset_defs
    if not rebuild_mathdb:
        if existing_dfs is not None:
            with existing_dfs.open("rb") as fh:
                syntdb = pickle.load(fh)
            dfs_mtime = existing_dfs.stat().st_mtime
        else:
            rebuild_mathdb = True
            new_dfs = True
    if rebuild_mathdb:
        syntdb = synt.makemathdb()
        dfs_mtime = -1.0

    synt.mathdb = syntdb
    synt.mathtf = {}
    synt.braceparens_allowed = not strict

    line_list = tex_path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)

    # Discover `\input <name>.(tdf|ldf)` header chain
    calling_list: list[str] = []
    df_suffix: str | None = None
    doc_name = tex_path.stem

    for raw_line in line_list:
        input_match = pattern.inputfile.match(raw_line)
        if input_match:
            called_fname = input_match.group(2)
            df_suffix = "." + input_match.group(3)
            if called_fname == "utility":
                continue
            if called_fname == doc_name:
                break
            calling_list.append(called_fname)
    else:
        raise ParseError(f"\\input {doc_name}.[lt]df call not found in {tex_path}")

    assert df_suffix is not None
    syntax_header_name = f"{doc_name}{df_suffix}"

    messages: list[str] = []

    # Ensure each referenced parent document's `.dfs` exists and is up to date
    for called_fname in calling_list:
        called_tex = resolve_path(f"{called_fname}.tex", extra_dirs=[doc_dir])
        called_df = resolve_path(f"{called_fname}{df_suffix}", extra_dirs=[doc_dir])
        if called_tex is None:
            raise ParseError(f"Referenced document not found: {called_fname}.tex")
        if called_df is None:
            raise ParseError(f"Referenced header not found: {called_fname}{df_suffix}")

        called_dfs = resolve_path(f"{called_fname}.dfs", extra_dirs=[doc_dir])
        needs_parse = (
            called_dfs is None
            or called_dfs.stat().st_mtime < called_df.stat().st_mtime
            or called_dfs.stat().st_mtime < called_tex.stat().st_mtime
        )

        if needs_parse:
            messages.append(f"Parsing dependency {called_fname}...")
            # Save current engine state before recursive parse
            saved_mathdb = synt.mathdb
            saved_mathtf = synt.mathtf
            saved_brace = synt.braceparens_allowed
            try:
                dep_result = parse_document(
                    called_tex,
                    math_only=True,
                    quiet=True,
                    reset_defs=True,
                    dfs_output_dir=get_cache_dir()
                    if _is_inside_bundled_data(called_tex)
                    else called_tex.parent,
                )
                called_dfs = dep_result.dfs_path
            finally:
                synt.mathdb = saved_mathdb
                synt.mathtf = saved_mathtf
                synt.braceparens_allowed = saved_brace
                set_search_dirs([doc_dir])

        assert called_dfs is not None
        if dfs_mtime < called_dfs.stat().st_mtime:
            with called_dfs.open("rb") as fh:
                pickled_db = pickle.load(fh)
            if syntdb:
                synt.dbmerge(syntdb, pickled_db)
            else:
                syntdb = pickled_db
            synt.mathdb = syntdb

    # Process this document's own header file
    header_path = resolve_path(syntax_header_name, extra_dirs=[doc_dir])
    if header_path is None:
        raise ParseError(f"Header file not found: {syntax_header_name}")

    if rebuild_mathdb or dfs_mtime < header_path.stat().st_mtime:
        dir_buf = io.StringIO()
        dir_ctx = contextlib.redirect_stdout(dir_buf) if quiet else contextlib.nullcontext()
        with dir_ctx, header_path.open(encoding="utf-8", errors="replace") as fh:
            for header_line in fh:
                if pattern.directive.match(header_line):
                    err = synt.process_directive(header_line)
                    if isinstance(err, str):
                        raise ParseError(
                            f"Error in {syntax_header_name}: {header_line.strip()} ({err})"
                        )

    # Single-expression parse mode
    if expression is not None:
        parsetree: list[Any] = []
        mode = [2]
        synt.mathparse(mode, [expression], parsetree)
        return ParseResult(tex_path=tex_path, expression_tree=parsetree)

    # Read transitive properties before full document parse
    if not math_only:
        for entry in syntdb[synt.MD_TRFILE]:
            prop_filename = entry[0]
            prop_path = resolve_path(prop_filename, extra_dirs=[doc_dir])
            if prop_path is None:
                raise ParseError(f"Transitive property file not found: {prop_filename}")
            prop.read_transitive_props(str(prop_path), entry, syntdb)

    defs = syntdb[synt.MD_DEFS]
    ctdefs = syntdb[synt.MD_CTDEFS]
    ndefs_old = sum(len(v) for v in defs.values()) + sum(len(v) for v in ctdefs.values())

    # Capture noisy engine stdout when quiet=True
    buf = io.StringIO()
    ctx = contextlib.redirect_stdout(buf) if quiet else contextlib.nullcontext()
    try:
        with ctx:
            doc = document.Document(line_list, math_only, text_mode)
    except SystemExit as exc:
        detail = str(exc) if exc.code not in (None, 0) else buf.getvalue().strip()
        raise ParseError(detail or f"Failed to parse {tex_path}") from exc

    if text_mode:
        chunks: list[str] = []
        for k, block in enumerate(doc.blocklist):
            if k % 2 == 0:
                for item in block:
                    for token in list(item)[:-2]:
                        chunks.append(str(token))
        return ParseResult(tex_path=tex_path, doc=doc, text_output=" ".join(chunks))

    ndefs_new = sum(len(v) for v in defs.values()) + sum(len(v) for v in ctdefs.values())
    new_definitions = ndefs_new - ndefs_old

    pfs_path: Path | None = None
    if not math_only:
        pfs_path = (
            get_cache_dir() / f"{tex_path.stem}.pfs"
            if _is_inside_bundled_data(tex_path)
            else tex_path.with_suffix(".pfs")
        )
        with pfs_path.open("wb") as fh:
            pickle.dump(doc, fh)

    if (
        existing_dfs is not None
        and not _is_inside_bundled_data(existing_dfs)
        and dfs_output_dir is None
    ):
        dfs_out = existing_dfs
    else:
        dfs_out = _default_dfs_output_path(tex_path, dfs_output_dir)

    with dfs_out.open("wb") as fh:
        pickle.dump(synt.mathdb, fh)

    trc_path: Path | None = None
    if synt.mathtf:
        trc_path = (
            get_cache_dir() / f"{tex_path.stem}.trc"
            if _is_inside_bundled_data(tex_path)
            else tex_path.with_suffix(".trc")
        )
        premise_trace_function = {(tex_path.name, n): synt.mathtf[n] for n in synt.mathtf}
        with trc_path.open("wb") as fh:
            pickle.dump(premise_trace_function, fh)

    return ParseResult(
        tex_path=tex_path,
        dfs_path=dfs_out,
        pfs_path=pfs_path,
        trc_path=trc_path,
        doc=doc,
        new_definitions=new_definitions,
        created_dfs=new_dfs,
        messages=messages,
    )
