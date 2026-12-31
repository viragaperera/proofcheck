"""Proposition and note renumbering services (`renum` and `renote`)."""

from __future__ import annotations

import io
import re
import time
from dataclasses import dataclass, field
from pathlib import Path

from proofcheck.engine import pattern
from proofcheck.engine.document import build_blocklist
from proofcheck.paths import resolve_document_stem


class RenumberError(Exception):
    """Raised when renumbering fails."""


@dataclass
class RenumResult:
    """Summary of a proposition renumbering run."""

    output_path: Path
    rnm_path: Path | None = None
    changes: dict[str, str] = field(default_factory=dict)
    warnings: list[str] = field(default_factory=list)


@dataclass
class RenoteResult:
    """Summary of a proof note renumbering run."""

    tex_path: Path
    renoted_theorems: list[tuple[str, list[str], list[str]]] = field(default_factory=list)
    repeated_notes: list[tuple[str, list[str]]] = field(default_factory=list)


_LATEX_SECTIONINGS = {
    "chapter",
    "section",
    "subsection",
    "subsubsection",
    "paragraph",
    "subparagraph",
}


def _shorten(long_format: str, short_format: str, long_ref: str) -> str:
    long_refnums = long_ref.split(".")
    long_refunits = long_format.split(".")
    short_refunits = short_format.split(".")
    short_refnums = [
        long_refnums[k] for k in range(len(long_refunits)) if long_refunits[k] in short_refunits
    ]
    return ".".join(short_refnums)


def renumber_propositions(
    file_arg: str | Path,
    *,
    full_prop_labels: bool = False,
    outfile: str | Path | None = None,
    renum_file: str | Path | None = None,
    suffix: str | None = None,
    zero_plus: bool = False,
) -> RenumResult:
    """Renumber propositions and update references in a ProofCheck `.tex` document."""
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    if not tex_path.is_file():
        raise RenumberError(f"File not found: {tex_path}")

    if suffix or zero_plus:
        if not renum_file:
            raise RenumberError("Must specify the '.rnm' file when using --suffix or --zero-plus.")
        if suffix and zero_plus:
            raise RenumberError("Cannot use --zero-plus and --suffix together.")
    elif renum_file:
        raise RenumberError("Must specify --zero-plus or --suffix when using --renum-file.")

    ldf_path = stem.with_suffix(".ldf")
    tdf_path = stem.with_suffix(".tdf")
    if ldf_path.is_file():
        df_lines = ldf_path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        latex_flag = True
        refnum_format = "section.prop"
    elif tdf_path.is_file():
        df_lines = tdf_path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
        latex_flag = False
        refnum_format = "chap.prop"
    else:
        df_lines = []
        latex_flag = False
        refnum_format = "chap.prop"

    unit_list = refnum_format.split(".")
    num_nums = len(unit_list)
    init_list = ["1"] * num_nums
    propnum_format = refnum_format
    propnum_format_defined = False
    warnings: list[str] = []

    for r in df_lines:
        directivem = pattern.directive.match(r)
        if not directivem:
            continue
        if directivem.group(1) == "refnum_format:":
            if propnum_format_defined:
                raise RenumberError(
                    "refnum_format definition must come before propnum_format definition."
                )
            arglist = directivem.group(2).split()
            refnum_format = arglist[0]
            unit_list = refnum_format.split(".")
            for item in unit_list:
                if item not in ("prop", "chap") and item not in _LATEX_SECTIONINGS:
                    warnings.append(f"Unfamiliar unit in refnum_format: {item}")
            num_nums = len(unit_list)
            if len(arglist) > 1 and arglist[1].count(".") + 1 == num_nums:
                init_list = arglist[1].split(".")
                for item in init_list:
                    if not item.isdigit():
                        raise RenumberError(f"Initial counter value must be numeric: {item}")
            else:
                init_list = ["1"] * num_nums
        elif directivem.group(1) == "propnum_format:":
            propnum_format = directivem.group(2).rstrip()
            for x in propnum_format.split("."):
                if x not in refnum_format:
                    raise RenumberError(f"{x} is not a reference format unit.")
            propnum_format_defined = True

    if not propnum_format_defined:
        propnum_format = refnum_format

    adjusted_init_list = [
        init_list[k] if k + 1 == num_nums else str(int(init_list[k]) - 1) for k in range(num_nums)
    ]
    ref_unit = re.compile(
        pattern.latex_unit_prefix + "(" + "|".join(unit_list) + ")" + pattern.latex_unit_suffix
    )

    linelist = tex_path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
    change_num: dict[str, str] = {}
    outlist: list[str] = []
    inlist: list[str] = []
    rnm_path: Path | None = None

    if renum_file:
        rpath = Path(renum_file)
        if not rpath.is_file():
            raise RenumberError(f"Cannot open renum file: {rpath}")
        for line in rpath.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) != 2:
                raise RenumberError(f"Invalid line in {rpath}: {line}")
            outlist.append(parts[1])
            inlist.append(parts[0])
            change_num[parts[1]] = parts[0]
    else:
        newlinelist: list[str] = []
        new_refstrings = adjusted_init_list[:]
        new_ref = ".".join(new_refstrings)
        reflist: list[str] = []
        old_propnum_len = num_nums

        for r in linelist:
            ref_unitm = ref_unit.match(r)
            propnumm = pattern.propnum.match(r)
            chaptheadm = pattern.chapthead.match(r)
            if propnumm:
                old_propnum = propnumm.group("refnum")
                old_propnum_len = old_propnum.count(".") + 1
                if old_propnum_len != num_nums:
                    old_refstrings = new_refstrings[
                        : num_nums - old_propnum_len
                    ] + old_propnum.split(".")
                    old_ref = ".".join(old_refstrings)
                else:
                    old_ref = old_propnum
                if old_ref in reflist:
                    raise RenumberError(f"{old_ref} is a duplicate reference!")
                reflist.append(old_ref)
                if new_ref != old_ref:
                    outlist.append(old_ref)
                    inlist.append(new_ref)
                    change_num[old_ref] = new_ref
                new_refstrings = new_ref.split(".")
                if old_propnum_len != num_nums:
                    r = re.sub(re.escape(old_propnum), old_ref, r, count=1)
                new_refstrings[-1] = str(int(new_refstrings[-1]) + 1)
                new_ref = ".".join(new_refstrings)
            elif ref_unitm and ref_unitm.group(1) in unit_list:
                new_refnums = [int(x) for x in new_ref.split(".")]
                level = ref_unitm.group(1)
                level_found = False
                for k in range(num_nums):
                    if unit_list[k] == level:
                        new_refnums[k] += 1
                        level_found = True
                    elif level_found and k + 1 == num_nums:
                        new_refnums[k] = int(init_list[k])
                    elif level_found:
                        new_refnums[k] = int(init_list[k]) - 1
                new_refstrings = [str(x) for x in new_refnums]
                new_ref = ".".join(new_refstrings)

                if chaptheadm and not latex_flag:
                    old_num = chaptheadm.group(1)
                    new_num = new_refstrings[0]
                    if old_num != new_num:
                        r = re.sub(old_num, new_num, r, count=1)

            newlinelist.append(r)

        linelist = newlinelist
        if (
            not full_prop_labels
            and not (propnum_format.count(".") + 1 < old_propnum_len)
            and not outlist
        ):
            return RenumResult(
                output_path=Path(outfile) if outfile else tex_path, warnings=warnings
            )

        if outlist:
            t = time.localtime()
            rnm_path = stem.parent / f"{stem.name}-{t[1]}-{t[0]}.rnm"
            with rnm_path.open("w", encoding="utf-8") as fh:
                fh.write(f"# Renumbering of {tex_path.name}\n")
                fh.write(f"# {time.asctime(t)}\n")
                fh.write("#  New  Old\n")
                for new_n, old_n in zip(inlist, outlist, strict=True):
                    fh.write(f"{new_n}  {old_n}\n")

    def _changefun(match: re.Match[str]) -> str:
        val = match.group(0)
        return change_num.get(val, val)

    numrepstr = r"\.".join([r"\d+"] * num_nums)
    if suffix:
        refpat = re.compile(numrepstr + r"(?=" + re.escape(suffix) + r"(?!\w))")
    elif zero_plus:
        refpat = re.compile(r"(?<=(?<!\w)0)" + numrepstr)
    else:
        refpat = re.compile(numrepstr + r"(?!\w)")

    blocklist = build_blocklist(linelist)
    strings: list[str] = []
    for i, block in enumerate(blocklist):
        if i & 1:
            for pointed in block:
                strings.append(pointed[0])
        else:
            for pointed in block:
                strings.append(refpat.sub(_changefun, pointed[0]))

    newfilestring = "".join(strings)
    out_path = Path(outfile) if outfile else tex_path
    lines_out = io.StringIO(newfilestring).readlines()

    with out_path.open("w", encoding="utf-8") as fh:
        if not full_prop_labels and refnum_format.count(".") > propnum_format.count("."):
            for r in lines_out:
                propnumm = pattern.propnum.match(r)
                if propnumm:
                    long_num = propnumm.group("refnum")
                    short_num = _shorten(refnum_format, propnum_format, long_num)
                    r = re.sub(re.escape(long_num), short_num, r, count=1)
                fh.write(r)
        else:
            fh.writelines(lines_out)

    return RenumResult(
        output_path=out_path, rnm_path=rnm_path, changes=change_num, warnings=warnings
    )


def renumber_notes(file_arg: str | Path) -> RenoteResult:
    """Renumber sequential `\\note` items and their `.N` references inside each proof."""
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    if not tex_path.is_file():
        raise RenumberError(f"File not found: {tex_path}")

    raw_lines = tex_path.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
    result = RenoteResult(tex_path=tex_path)

    lines: list[str] = []
    newlines: list[str] = []
    outlist: list[str] = []
    inlist: list[str] = []
    oldthnum = ""
    newthnum = ""
    ncount = 0

    for idx in range(len(raw_lines) + 1):
        r = raw_lines[idx] if idx < len(raw_lines) else ""
        propnumm = pattern.propnum.match(r) if r else None
        notem = pattern.note.match(r) if r else None

        if propnumm or not r:
            if propnumm:
                newthnum = propnumm.group("refnum")
            reps: list[str] = []
            if outlist:
                repcheck = sorted(outlist)
                for i in range(len(repcheck) - 1):
                    if repcheck[i] == repcheck[i + 1]:
                        reps.append(repcheck[i])

            if reps or not outlist:
                fixlines = newlines
            else:
                fixlines = []
                note_num = 1
                for s in newlines:
                    nm = pattern.note.match(s)
                    if nm:
                        oldnum = nm.group(1)
                        s = s.replace(oldnum, str(note_num), 1)
                        note_num += 1
                    refpatm = pattern.noteref.match(s)
                    newr = s[refpatm.end(3) :] if refpatm else ""
                    while refpatm:
                        ref = refpatm.group(2)
                        if ref in outlist:
                            newr = inlist[outlist.index(ref)] + refpatm.group(3) + newr
                        else:
                            newr = ref + refpatm.group(3) + newr
                        s = s[: refpatm.start(2)]
                        refpatm = pattern.noteref.match(s)
                    fixlines.append(s + newr)

            lines.extend(fixlines)
            if reps:
                result.repeated_notes.append((oldthnum, reps))
            elif inlist:
                result.renoted_theorems.append((oldthnum, inlist[:], outlist[:]))

            newlines = []
            inlist = []
            outlist = []
            ncount = 0

        if not r:
            break

        if notem:
            num = notem.group(1)
            ncount += 1
            new_ref = str(ncount)
            if new_ref != num:
                outlist.append(num)
                inlist.append(new_ref)
        newlines.append(r)
        oldthnum = newthnum

    tex_path.write_text("".join(lines), encoding="utf-8")
    return result
