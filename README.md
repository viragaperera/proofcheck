# ProofCheck

Verify mathematical proofs written in TeX and LaTeX.

## Quick Start

Requires **Python 3.10+**.

```bash
# Install with uv (recommended)
uv tool install .

# Or install with pip
pip install .
```

Run it on an example proof:

```bash
proofcheck check examples/divides.tex
```

## Common Commands

```bash
# Check all proofs in a document (auto-parses if needed)
proofcheck check examples/divides.tex

# Check a single theorem with step-by-step output
proofcheck check examples/divides.tex 1.2

# Parse a document or a single math expression
proofcheck parse examples/divides.tex
proofcheck parse examples/divides.tex -e "(a \divides b)"

# Audit theorem dependencies
proofcheck audit examples/cantor.tex 2.10

# Renumber propositions or proof notes
proofcheck renum myproof.tex
proofcheck renote myproof.tex

# Inspect compiled .dfs, .pfs, or .trc files
proofcheck inspect examples/divides.pfs
```

Run `proofcheck --help` or `proofcheck <command> --help` for all options.

## Optional: Typesetting with TeX

If you have TeX Live installed and want to typeset ProofCheck documents directly with `tex` or `pdflatex`, install the bundled macros and fonts into your local TeX tree:

```bash
proofcheck install-tex
```

## Development

```bash
uv sync
uv run pytest
uv run ruff check src tests
```

## Credits

ProofCheck was originally developed by **Bob Neveln** and **Bob Alps**. See the original paper, [*ProofCheck: Writing and checking complete proofs in LaTeX*](https://tug.org/TUGboat/tb30-2/tb95neveln.pdf) (*TUGboat*, Vol. 30, No. 2, 2009).

## License

Licensed under the [GNU General Public License v3.0 or later (GPL-3.0-or-later)](https://www.gnu.org/licenses/gpl-3.0.html).
