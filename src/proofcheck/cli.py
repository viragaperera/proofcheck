"""Unified command-line interface for ProofCheck."""

from __future__ import annotations

from pathlib import Path
from typing import Annotated

import typer
from rich.console import Console
from rich.panel import Panel
from rich.table import Table

from proofcheck import __version__
from proofcheck.services.auditor import AuditError, audit_theorem
from proofcheck.services.checker import CheckError, CheckOptions, check_proofs
from proofcheck.services.inspector import InspectError, init_trace_file, inspect_file
from proofcheck.services.parser import ParseError, parse_document
from proofcheck.services.renumber import RenumberError, renumber_notes, renumber_propositions
from proofcheck.services.tex_installer import TexInstallError, install_tex_files

app = typer.Typer(
    name="proofcheck",
    help="Verify mathematical proofs written in TeX and LaTeX.",
    no_args_is_help=True,
    rich_markup_mode="rich",
)
console = Console()
err_console = Console(stderr=True)


def _version_callback(value: bool) -> None:
    if value:
        console.print(f"proofcheck {__version__}")
        raise typer.Exit()


@app.callback()
def main(
    version: Annotated[
        bool,
        typer.Option(
            "--version",
            "-V",
            help="Show version and exit.",
            callback=_version_callback,
            is_eager=True,
        ),
    ] = False,
) -> None:
    """ProofCheck: verify mathematical proofs written in TeX and LaTeX."""


@app.command()
def check(
    file: Annotated[Path, typer.Argument(help="TeX document to check (with or without .tex).")],
    target: Annotated[
        str,
        typer.Argument(help="Theorem number, line number, or regex pattern (default: all proofs)."),
    ] = ".",
    case_flags: Annotated[
        bool, typer.Option("-c", "--case-flags", help="Show unification case flags.")
    ] = False,
    show_rules: Annotated[
        bool, typer.Option("-i", "--inference-rules", help="Display each matched inference rule.")
    ] = False,
    line_num: Annotated[
        int | None, typer.Option("-l", "--line-num", help="Test only the rule on this line number.")
    ] = None,
    multiline: Annotated[
        bool, typer.Option("-m", "--multiline", help="Display multiline transitivity checks.")
    ] = False,
    rules: Annotated[
        str | None, typer.Option("-r", "--rules", help="Custom rules of inference file.")
    ] = None,
    tracing: Annotated[
        bool, typer.Option("-t", "--tracing", help="Trace premises for relevant logic.")
    ] = False,
    transitives: Annotated[
        bool, typer.Option("-T", "--transitives", help="Show parsed transitive attempts.")
    ] = False,
    verbose: Annotated[
        bool, typer.Option("-v", "--verbose", help="Show verbose output from the unifier.")
    ] = False,
) -> None:
    """Check one or all proofs in a TeX document (auto-parses if needed)."""
    opts = CheckOptions(
        case_flags=case_flags,
        show_rules=show_rules,
        line_num=line_num,
        multiline=multiline,
        rules_file=rules,
        tracing=tracing,
        show_transitives=transitives,
        verbose=verbose,
    )
    try:
        summary = check_proofs(file, target=target, options=opts)
    except CheckError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    if summary.single_target:
        res = summary.results[0]
        console.print(res.output, markup=False, end="")
        if not res.passed:
            raise typer.Exit(code=1)
        return

    table = Table(title=f"ProofCheck: {summary.tex_path.name}", show_lines=False)
    table.add_column("Reference", style="cyan", no_wrap=True)
    table.add_column("Kind", style="dim")
    table.add_column("Status")

    for res in summary.results:
        kind = "Derivation" if res.is_derivation else "Proof"
        status = "[green]checked[/green]" if res.passed else "[bold red]FAILED[/bold red]"
        table.add_row(res.ref, kind, status)

    console.print(table)

    parts = []
    if summary.derivations_checked:
        word = "derivation" if summary.derivations_checked == 1 else "derivations"
        parts.append(f"{summary.derivations_checked} {word} checked")
    if summary.proofs_checked:
        word = "proof" if summary.proofs_checked == 1 else "proofs"
        parts.append(f"{summary.proofs_checked} {word} checked")
    if summary.failed:
        parts.append(f"[bold red]{len(summary.failed)} failed[/bold red]")

    if parts:
        console.print(" | ".join(parts))

    if summary.failed:
        raise typer.Exit(code=1)


@app.command()
def parse(
    file: Annotated[Path, typer.Argument(help="TeX document to parse (with or without .tex).")],
    expression: Annotated[
        str | None, typer.Option("-e", "--expression", help="Parse a single math expression.")
    ] = None,
    math_only: Annotated[
        bool, typer.Option("-m", "--math-only", help="Check math syntax only, not proofs.")
    ] = False,
    quiet: Annotated[bool, typer.Option("-q", "--quiet", help="Suppress parser output.")] = False,
    reset_defs: Annotated[
        bool, typer.Option("-r", "--reset-defs", help="Rebuild syntax definitions from scratch.")
    ] = False,
    strict: Annotated[
        bool, typer.Option("-s", "--strict", help="Disallow braces as parentheses.")
    ] = False,
    text_mode: Annotated[
        bool, typer.Option("-t", "--text-mode", help="Output non-math text only.")
    ] = False,
) -> None:
    """Parse a TeX document and generate its .pfs and .dfs files."""
    try:
        result = parse_document(
            file,
            expression=expression,
            math_only=math_only,
            quiet=quiet,
            reset_defs=reset_defs,
            strict=strict,
            text_mode=text_mode,
        )
    except ParseError as exc:
        err_console.print(f"[bold red]Parse error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    if result.expression_tree is not None:
        console.print(result.expression_tree)
        return

    if text_mode:
        console.print(result.text_output, markup=False)
        return

    if quiet:
        return

    if math_only:
        if result.new_definitions == 1:
            console.print("1 new definition (or primitive) processed.")
        elif result.new_definitions > 1:
            console.print(f"{result.new_definitions} new definitions (or primitives) processed.")
        else:
            console.print("[green]Math syntax parsed cleanly.[/green]")
    elif result.doc is not None:
        console.print(str(result.doc), markup=False)

    if result.created_dfs and result.dfs_path is not None:
        console.print(f"[dim]Created {result.dfs_path}[/dim]")


@app.command()
def audit(
    file: Annotated[Path, typer.Argument(help="TeX document to audit.")],
    num: Annotated[str, typer.Argument(help="Theorem number to audit (e.g. 2.10).")],
    all_dependencies: Annotated[
        bool,
        typer.Option("-a", "--all-dependencies", help="Include external (0-prefixed) references."),
    ] = False,
) -> None:
    """Show which theorems depend on a theorem and which theorems it needs."""
    try:
        result = audit_theorem(file, num, all_dependencies=all_dependencies)
    except AuditError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    for src, missing in result.missing_refs:
        err_console.print(
            f"[yellow]Warning:[/yellow] Non-existent reference in proof of {src}: {missing}"
        )

    lines = [
        f"[bold]Used by ({len(result.used_by)}):[/bold] "
        + (", ".join(result.used_by) if result.used_by else "none"),
        f"[bold]Needs ({len(result.needs)}):[/bold] "
        + (", ".join(result.needs) if result.needs else "none"),
    ]
    if all_dependencies:
        lines.append(
            f"[bold]External references ({len(result.external_refs)}):[/bold] "
            + (", ".join(result.external_refs) if result.external_refs else "none")
        )
    console.print(Panel("\n".join(lines), title=f"Audit: Theorem {result.theorem}"))


@app.command()
def renum(
    file: Annotated[Path, typer.Argument(help="TeX document whose propositions to renumber.")],
    full_prop_labels: Annotated[
        bool, typer.Option("-f", "--full-prop-labels", help="Use complete proposition labels.")
    ] = False,
    outfile: Annotated[
        Path | None, typer.Option("-o", "--outfile", help="Write output to a different file.")
    ] = None,
    renum_file: Annotated[
        Path | None, typer.Option("-r", "--renum-file", help="Apply an existing .rnm mapping file.")
    ] = None,
    suffix: Annotated[
        str | None, typer.Option("-s", "--suffix", help="Replace references with this suffix.")
    ] = None,
    zero_plus: Annotated[
        bool, typer.Option("-z", "--zero-plus", help="Apply 0-prefixed replacements.")
    ] = False,
) -> None:
    """Renumber propositions and update references throughout a TeX document."""
    try:
        result = renumber_propositions(
            file,
            full_prop_labels=full_prop_labels,
            outfile=outfile,
            renum_file=renum_file,
            suffix=suffix,
            zero_plus=zero_plus,
        )
    except RenumberError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    for warning in result.warnings:
        err_console.print(f"[yellow]Warning:[/yellow] {warning}")

    if not result.changes:
        console.print("No numbering changes needed.")
    else:
        console.print(
            f"[green]Updated {len(result.changes)} proposition(s)[/green] -> {result.output_path}"
        )
        if result.rnm_path:
            console.print(f"[dim]Mapping saved to {result.rnm_path}[/dim]")


@app.command()
def renote(
    file: Annotated[Path, typer.Argument(help="TeX document whose proof notes to renumber.")],
) -> None:
    """Renumber proof notes sequentially within each theorem."""
    try:
        result = renumber_notes(file)
    except RenumberError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    for thm, reps in result.repeated_notes:
        err_console.print(f"[yellow]Repeated notes in theorem {thm}:[/yellow] {', '.join(reps)}")
    for thm, new_nums, old_nums in result.renoted_theorems:
        console.print(f"Renoted theorem {thm}: {old_nums} -> {new_nums}")
    if not result.repeated_notes and not result.renoted_theorems:
        console.print("All proof notes are already numbered sequentially.")


@app.command()
def inspect(
    file: Annotated[Path, typer.Argument(help="Compiled .dfs, .pfs, or .trc file to inspect.")],
) -> None:
    """Inspect a compiled .dfs, .pfs, or .trc file."""
    try:
        output = inspect_file(file)
    except InspectError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc
    console.print(output, markup=False)


@app.command("init-trace")
def init_trace(
    file: Annotated[Path, typer.Argument(help="TeX document to initialize a .trc file for.")],
) -> None:
    """Create a default relevance-logic .trc tracer file for a document."""
    try:
        trc_path = init_trace_file(file)
    except InspectError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc
    console.print(f"[green]Created {trc_path}[/green]")


@app.command("install-tex")
def install_tex(
    target: Annotated[
        Path | None,
        typer.Option("--target", "-t", help="Target texmf directory (auto-detected if omitted)."),
    ] = None,
) -> None:
    """Optionally install ProofCheck TeX macros, libraries, and fonts into TeX Live."""
    try:
        result = install_tex_files(target)
    except TexInstallError as exc:
        err_console.print(f"[bold red]Error:[/bold red] {exc}")
        raise typer.Exit(code=1) from exc

    console.print(f"[green]Installed {result.copied_files} files[/green] into {result.texmf_dir}")
    if result.ran_mktexlsr:
        console.print("[dim]Updated TeX filename database with mktexlsr.[/dim]")
    else:
        console.print("[yellow]Note:[/yellow] mktexlsr was not run; run it manually if needed.")
