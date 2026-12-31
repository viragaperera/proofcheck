"""Proof checking service for ProofCheck documents."""

from __future__ import annotations

import io
import itertools
import pickle
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any
from urllib.request import urlretrieve

from proofcheck.engine import pattern, prop, search, synt
from proofcheck.engine.simplify import simplify as simplify_trace
from proofcheck.paths import resolve_document_stem, resolve_path, set_search_dirs
from proofcheck.services.parser import ParseError, parse_document


class CheckError(Exception):
    """Raised when proof checking cannot proceed due to missing files or invalid input."""


@dataclass
class CheckOptions:
    """Configuration flags for checking proofs."""

    case_flags: bool = False
    show_rules: bool = False
    line_num: int | None = None
    multiline: bool = False
    rules_file: str | None = None
    tracing: bool = False
    show_transitives: bool = False
    verbose: bool = False


@dataclass
class ProofCheckResult:
    """Verification outcome for a single theorem proof or rule derivation."""

    ref: str
    passed: bool
    is_derivation: bool
    output: str = ""


@dataclass
class CheckSummary:
    """Aggregated result of checking one or more proofs in a document."""

    tex_path: Path
    results: list[ProofCheckResult] = field(default_factory=list)
    single_target: bool = False

    @property
    def proofs_checked(self) -> int:
        return sum(1 for r in self.results if r.passed and not r.is_derivation)

    @property
    def derivations_checked(self) -> int:
        return sum(1 for r in self.results if r.passed and r.is_derivation)

    @property
    def failed(self) -> list[ProofCheckResult]:
        return [r for r in self.results if not r.passed]

    @property
    def all_passed(self) -> bool:
        return bool(self.results) and all(r.passed for r in self.results)


class _ProofChecker:
    """Stateful runner for verifying proofs within a single loaded document."""

    def __init__(
        self,
        tex_path: Path,
        doc: Any,
        syntdb: list[Any],
        rulelist: list[Any],
        reductionlist: list[Any],
        options: CheckOptions,
        premise_trace_function: dict[Any, Any] | None = None,
    ) -> None:
        self.tex_path = tex_path
        self.filename = tex_path.name
        self.doc = doc
        self.syntdb = syntdb
        self.rulelist = rulelist
        self.reductionlist = reductionlist
        self.options = options
        self.premise_trace_function = premise_trace_function or {}

    def fetch_external_refs(self, file_refkey: str, filerefnums: list[str]) -> None:
        extfile = self.syntdb[synt.MD_REFD]
        target = extfile[file_refkey]
        if target.startswith(("http://", "https://")):
            try:
                tempfilename, _ = urlretrieve(target)
                line_list = (
                    Path(tempfilename)
                    .read_text(encoding="utf-8", errors="replace")
                    .splitlines(keepends=True)
                )
            except Exception as exc:
                raise CheckError(f"Accessing {target} failed: {exc}") from exc
        else:
            resolved = resolve_path(target, extra_dirs=[self.tex_path.parent])
            if resolved is None:
                raise CheckError(f"External reference file not found: {target}")
            line_list = resolved.read_text(encoding="utf-8", errors="replace").splitlines(
                keepends=True
            )

        filerefnums_copy = filerefnums[:]
        linetail = [line_list[0], 0, 1, line_list]
        r = linetail[0]
        while r:
            propnumm = pattern.propnum.match(r)
            if propnumm:
                thm_ref = propnumm.group("refnum")
                thm_reflist = thm_ref.split(".")
                sreference = thm_reflist[0]
                reference = thm_reflist[1]
                if file_refkey == "0":
                    current_ref = file_refkey + sreference + "." + reference
                    current_key = current_ref
                else:
                    current_ref = sreference + "." + reference
                    current_key = current_ref + file_refkey
                if current_ref in filerefnums:
                    beginmaths = pattern.beginmath.search(r)
                    assert beginmaths is not None
                    linetail[0] = r[beginmaths.end(1) :]
                    reffed_item = synt.fetchformula(linetail)
                    if reffed_item:
                        wp = reffed_item[2]
                    else:
                        raise CheckError(f"External reference {current_key} failed to parse.")
                    self.doc.basic_ref[current_key] = [wp, synt.varlist(wp)]
                    if current_ref in filerefnums_copy:
                        filerefnums_copy.remove(current_ref)
                    else:
                        raise CheckError(f"{current_ref} repeated in {target}")
            synt.getline(linetail)
            r = linetail[0]

        if filerefnums_copy:
            label = "Reference" if len(filerefnums_copy) == 1 else "References"
            raise CheckError(f"{label} not found: {', '.join(filerefnums_copy)}")

    def search_transitive_rules(
        self, tran_inst: list[Any], takenvars: list[str], localvars: list[str], outfile: io.StringIO
    ) -> Any:
        pr_form = prop.deep(tran_inst[0])
        pq_form = prop.deep(tran_inst[1])
        qr_form = prop.deep(tran_inst[2])
        instance = [pq_form, qr_form]
        result = search.search_rules(
            pr_form, instance, ["$", "-", "$"], takenvars, localvars, rules=self.rulelist
        )
        if self.options.show_transitives:
            print("pq_form  ====", pq_form, file=outfile)
            print("qr_form  ====", qr_form, file=outfile)
            print("pr_form  ====", pr_form, file=outfile)
            if result == 0:
                print("Transitivity step not checked.", file=outfile)
            else:
                print("This Transitivity step ok", file=outfile)
        return result

    def ancestors(self, proof: Any, c: int, choice: Any) -> Any:
        deduction_rule = proof.deductionrule
        single_line_flag = proof.notelist[c - 1].single_line
        if not single_line_flag:
            raise CheckError("Tracing is not supported for multi-line notes.")

        parsed_reference = proof.notelist[c - 1].parsed_reference
        if parsed_reference == ["G"]:
            return ["{'" + proof.numlist[c - 1] + "'}"]
        if "P" in parsed_reference:
            if len(parsed_reference) > 1 and choice:
                return self.ancestors(
                    proof, proof.note_num_consec[choice[proof.numlist[c - 1]]], choice
                )
            if len(parsed_reference) > 1:
                stringlist: list[str] = []
                for p in parsed_reference[1:]:
                    if p == ",":
                        stringlist.append("&")
                    elif p.startswith("."):
                        z = self.ancestors(proof, proof.note_num_consec[p], choice)
                        if isinstance(z, str):
                            return z
                        stringlist.extend(z)
                return stringlist
            if deduction_rule:
                raise CheckError("Unexpected standalone P in deduction rule tracing.")
            return ["{'" + proof.numlist[c - 1] + "'}"]

        try:
            inference_rule = proof.notelist[c - 1].inference_rule
        except AttributeError:
            return f"Tracing requires a proof that checks. Note {c - 1} doesn't check."

        if not inference_rule.tracefun:
            y = self.premise_trace_function.get(
                (inference_rule.rulefile, inference_rule.linenum), -1
            )
            if y != -1:
                inference_rule.tracefun = y
            else:
                return (
                    f"No premise tracing function established for: "
                    f"{inference_rule.rulefile} {inference_rule.linenum}"
                )

        arglist: list[Any] = []
        h_spot_past = False
        for x in parsed_reference:
            if x[0].isdigit():
                arglist.append(["set()"])
            elif x.startswith(".") and h_spot_past:
                arglist.append(["{'" + x + "'}"])
            elif x.startswith("."):
                z = self.ancestors(proof, proof.note_num_consec[x], choice)
                if isinstance(z, str):
                    return z
                arglist.append(z)
            elif x == "H" and deduction_rule:
                h_spot_past = True
                arglist.append(x)
            else:
                arglist.append(x)

        tracefun = inference_rule.tracefun
        if "H" in parsed_reference:
            h_spot_past = False
            stringlist = []
            for x in arglist:
                if x == "H":
                    h_spot_past = True
                    stringlist.append("-")
                elif h_spot_past and x == ",":
                    stringlist.append("-")
                elif x == ",":
                    stringlist.append("&")
                else:
                    stringlist.extend(x)
            return ["(", *stringlist, ")"]

        stringlist = []
        for x in tracefun:
            if isinstance(x, int):
                stringlist.extend(arglist[x])
            else:
                stringlist.append(x)
        return stringlist

    @staticmethod
    def revar(
        pexp: Any, vars_pexp: list[str], takenvars: list[str], fixedvars: list[str] | None = None
    ) -> Any:
        s = synt.freshsub(vars_pexp, takenvars, fixedvars if fixedvars is not None else [])
        return synt.subst(s[0], s[1], pexp)

    def check_premise_with_ref(
        self,
        proof: Any,
        parsed_item: Any,
        parsed_reference: list[str],
        infrule: Any,
        takenvars: list[str],
    ) -> bool:
        premise = infrule.premise_list()
        h_spot = premise.index("H")
        givenlist = premise[h_spot + 1 :]
        hencelist = premise[:h_spot]

        instance_list = []
        p_spot = parsed_reference.index("P")
        for t in parsed_reference[p_spot + 1 :]:
            if t[0].isdigit():
                instance_list.append(
                    self.revar(self.doc.prop_ref[t][0], self.doc.prop_ref[t][1], takenvars)
                )
            elif t[0] == ".":
                refnum = proof.note_num_consec[t]
                note = proof.notelist[refnum - 1]
                instance_list.append(
                    self.revar(
                        proof.note_reflist[refnum - 1],
                        note.varlist,
                        takenvars,
                        proof.given_varlist[refnum],
                    )
                )
            else:
                instance_list.append(t)

        return parsed_item in hencelist and givenlist == instance_list

    def search_with_ref(
        self,
        proof: Any,
        goal: Any,
        parsed_reference: list[str],
        takenvars: list[str],
        localvars: list[str],
        releasedvars: list[str] | None = None,
    ) -> Any:
        block_sub = synt.freshsub(releasedvars or [], takenvars) if "H" in parsed_reference else []
        premises = []
        for t in parsed_reference:
            if (t[0] == "0" and len(t) > 1 and t[1].isdigit()) or t[-1].islower():
                premises.append(
                    self.revar(
                        prop.deep(self.doc.basic_ref[t][0]), self.doc.basic_ref[t][1], takenvars
                    )
                )
            elif t[0].isdigit():
                premises.append(
                    self.revar(
                        prop.deep(self.doc.prop_ref[t][0]), self.doc.prop_ref[t][1], takenvars
                    )
                )
            elif t[0] == ".":
                refnum = proof.note_num_consec[t]
                note_vars = proof.notelist[refnum - 1].varlist
                if block_sub:
                    premise = synt.subst(block_sub[0], block_sub[1], proof.note_reflist[refnum - 1])
                    premises.append(
                        self.revar(
                            premise,
                            note_vars,
                            takenvars,
                            proof.given_varlist[refnum] + block_sub[0],
                        )
                    )
                else:
                    premise = proof.note_reflist[refnum - 1]
                    premises.append(
                        self.revar(premise, note_vars, takenvars, proof.given_varlist[refnum])
                    )

        if proof.ref.isdigit():
            return search.search_rules(
                goal,
                premises,
                parsed_reference,
                takenvars,
                localvars,
                linemax=proof.linenum - 1,
                rules=self.rulelist,
                debug_flag=self.options.verbose,
            )
        return search.search_rules(
            goal,
            premises,
            parsed_reference,
            takenvars,
            localvars,
            rules=self.rulelist,
            debug_flag=self.options.verbose,
        )

    def makeflags(self, linenumber: int) -> dict[str, int]:
        hasprop = self.syntdb[synt.MD_PROPGET]
        flags: dict[str, int] = {}
        for op in hasprop:
            flag = 0
            if "associative" in hasprop[op]:
                val = hasprop[op]["associative"]
                if val is True or val < linenumber:
                    flag |= 16
            if "commutative" in hasprop[op]:
                val = hasprop[op]["commutative"]
                if val is True or val < linenumber:
                    flag |= 8
            prop.propflags[op] = flag
            flags[op] = flag
        return flags

    def reportcheck(self, match: Any, outfile: io.StringIO) -> None:
        print(f"Checked with {match.rulefile} : {match.linenum}", file=outfile)
        if self.options.show_rules:
            print(f"\n{match.inferencerule.body}", file=outfile)
        if self.options.case_flags:
            print(f"caseflags: {match.caseflags}\n", file=outfile)
        else:
            print("", file=outfile)

    def prep(self, proof: Any) -> None:
        proof.propflags = self.makeflags(proof.linenum)
        proof.given_vars = {0: [[], []]}
        proof.given_varlist = ["placeholder"]
        proof.given_numlist = ["placeholder"]
        proof.used_notes = []
        proof.note_reflist = []

        current_givennums = [] if proof.shortproof else [0]
        global_givens: list[str] = []

        if proof.ref.isdigit():
            line_num: int | None = int(proof.ref)
            theorem_ref: str | None = None
        else:
            theorem_ref = proof.ref
            line_num = None

        infrule = None
        if line_num is not None:
            raw_infrule = self.doc.infruledict[line_num]
            infrule = prop.Rule(raw_infrule)
            for prem in infrule.body:
                if prem in synt.reference_punctuator_list:
                    continue
                for x in synt.nblist(prem):
                    if x not in global_givens and x not in search.fixed_variables:
                        global_givens.append(x)

        current_givenvars = global_givens[:]
        note_list = proof.notelist
        for c, note in enumerate(note_list, start=1):
            if note.single_line:
                if line_num is not None and c == len(note_list):
                    assert infrule is not None
                    note.parsed_item = prop.deep(infrule.body[-1])
                    parsed_item = note.parsed_item
                else:
                    parsed_item = prop.deep(note.parsed_item)

                nb_varlist = synt.nblist(note.parsed_item)
                if note.parsed_reference == 0:
                    raise CheckError(f"Bad reference in note {c}: By {note.raw_justification}")

                check_return = proof.checknoterefs(c, note.parsed_reference, current_givennums)
                noterefserror = ""
                parsed_reference = note.parsed_reference

                if "D" in parsed_reference:
                    noterefserror = "D not allowed in proofs"
                if "A" in parsed_reference:
                    noterefserror = "A not allowed in proofs"
                if c == len(note_list):
                    current_givennums.remove(0)
                    for z in proof.given_vars[0][1]:
                        if z in nb_varlist:
                            noterefserror = f"{z} cannot be exported."

                if "G" in parsed_reference:
                    current_givennums.append(c)
                    newvars = [x for x in nb_varlist if x not in current_givenvars]
                    proof.given_vars[c] = [newvars, []]
                elif "P" in parsed_reference:
                    if theorem_ref:
                        noterefserror = "P not allowed in proofs"
                    elif parsed_reference == ["P"]:
                        pass
                    elif infrule is not None and "H" not in infrule.premise_list():
                        noterefserror = "Premise has no H!"
                elif "S" in parsed_reference:
                    localtakenvars = synt.varlist(parsed_item)
                    for x in current_givenvars:
                        if x not in localtakenvars:
                            localtakenvars.append(x)
                    wp = prop.deep(parsed_item)
                    rule_match = search.search_rules(
                        wp, [], ["S"], localtakenvars, current_givenvars, rules=self.rulelist
                    )
                    if not rule_match:
                        noterefserror = "Set statement not justified."
                    else:
                        if rule_match.rulesubst:
                            rule_fixed_variables = [
                                synt.subst(rule_match.rulesubst[0], rule_match.rulesubst[1], var)
                                for var in rule_match.inferencerule.allvars
                                if var in search.fixed_variables
                            ]
                        else:
                            rule_fixed_variables = search.fixed_variables
                        for var in rule_match.subst:
                            if rule_match.subst[var] in rule_fixed_variables:
                                lastnum = current_givennums[-1]
                                proof.given_vars[lastnum][1].append(var)
                                break
                        else:
                            noterefserror = "No fixed variable matched!"

                if "H" in parsed_reference and not noterefserror and not check_return:
                    i = parsed_reference.index("H")
                    deleted_givennums = []
                    for x in parsed_reference[i:]:
                        if len(x) >= 2 and x[0] == ".":
                            y = proof.note_num_consec[x]
                            if y in current_givennums:
                                deleted_givennums.append(y)
                                for z in proof.given_vars[y][1]:
                                    if z in nb_varlist:
                                        noterefserror = f"{z} cannot be exported"
                            else:
                                noterefserror = f"{x} does not refer to a given."

                    while deleted_givennums:
                        y = current_givennums[-1]
                        if y in deleted_givennums:
                            deleted_givennums.remove(y)
                            current_givennums.pop()
                        else:
                            noterefserror = f" overlooked given note: {proof.numlist[y - 1][1:]}"
                            break

                if not noterefserror:
                    noterefserror = check_return
                note.error_message = noterefserror

                workparse = prop.deep(note.parsed_item)
                note.parsed_item = workparse
                proof.note_reflist.append(workparse)
            else:
                last_link = None
                for link in note.chain:
                    last_link = link
                    parsed_reference = link.parsed_reference
                    if parsed_reference == 0:
                        raise CheckError(
                            f"Bad reference in Note {proof.numlist[c - 1][1:]} By {link.raw_justification}"
                        )
                    for letter in ("H", "G", "S"):
                        if letter in parsed_reference:
                            noterefserror = f"{letter} not allowed in multi-line note"
                            break
                    else:
                        noterefserror = proof.checknoterefs(c, parsed_reference, current_givennums)
                    link.error_message = noterefserror

                assert last_link is not None
                last_goal = last_link.sigma_goals[-1]
                new_last_goal = prop.reduce(prop.deep(last_goal[0]), self.reductionlist)
                proof.note_reflist.append(new_last_goal)

            proof.given_numlist.append(current_givennums)
            current_givenvars = global_givens[:]
            for x in current_givennums:
                for y in proof.given_vars[x][0]:
                    if y not in current_givenvars:
                        current_givenvars.append(y)
                for y in proof.given_vars[x][1]:
                    if y not in current_givenvars:
                        current_givenvars.append(y)
            proof.given_varlist.append(current_givenvars)
            current_givennums = current_givennums[:]

        proof.outstanding_givens = current_givennums

    def check_one(self, proof: Any) -> ProofCheckResult:
        outfile = io.StringIO()
        prop.propflags = proof.propflags

        if proof.ref.isdigit():
            line_num: int | None = int(proof.ref)
            theorem_ref: str | None = None
        else:
            theorem_ref = proof.ref
            line_num = None

        infrule = None
        parsed_theorem = None
        if theorem_ref is not None:
            print(f"\nTheorem {theorem_ref} ", end="", file=outfile)
            reffed_item = self.doc.propdict[proof.ref]
            if not reffed_item:
                raise CheckError(f"Theorem {theorem_ref} failed to parse.")
            theorem = reffed_item[0]
            parsed_theorem = reffed_item[2]
            print(theorem, file=outfile)
            print("", file=outfile)
        elif line_num is not None:
            print(f"Inference rule line {line_num}:", file=outfile)
            raw_infrule = self.doc.infruledict[line_num]
            print(raw_infrule, file=outfile)
            try:
                infrule = prop.Rule(raw_infrule)
            except ValueError as exc:
                raise CheckError(
                    f"Rule at {self.filename}:{line_num} failed to parse: {exc}"
                ) from exc

        problem_found = False

        if proof.outstanding_givens:
            if len(proof.outstanding_givens) == 1:
                print(
                    f"Outstanding given: {proof.numlist[proof.outstanding_givens[0] - 1]}",
                    file=outfile,
                )
            else:
                givens_str = " ".join(proof.numlist[x - 1] for x in proof.outstanding_givens)
                print(f"Outstanding givens: {givens_str}", file=outfile)
            print("Not ready for QED.", file=outfile)
            problem_found = True

        if proof.shortproof:
            parsed_reference = proof.parsed_reference
            wkpth = prop.deep(parsed_theorem)
            localvars = synt.nblist(wkpth)
            takenvars = localvars[:]
            print(f"By {proof.raw_justification}", file=outfile)
            if parsed_reference == 0:
                raise CheckError(f"Bad reference in short proof of {proof.ref}")
            if "D" in parsed_reference:
                raise CheckError("Definitions are not checked.")
            if "A" in parsed_reference:
                raise CheckError("Axioms are not checked.")
            if "P" in parsed_reference:
                raise CheckError("P is used in derivations only.")
            for letter in ("G", "H", "S"):
                if letter in parsed_reference:
                    raise CheckError(f"{letter} not allowed in a short proof.")

            match_found = self.search_with_ref(proof, wkpth, parsed_reference, takenvars, localvars)
            if match_found:
                self.reportcheck(match_found, outfile)
            else:
                print("Not checked.\n", file=outfile)
                problem_found = True

        note_list = proof.notelist
        for c, note in enumerate(note_list, start=1):
            if note.single_line:
                parsed_item = note.parsed_item
                if isinstance(parsed_item, list) and parsed_item[0] in [10, 11]:
                    parsed_item = parsed_item[1]
                if c == len(note_list):
                    print(f"QED By {note.raw_justification}", file=outfile)
                else:
                    frags = " ".join(note.textfragments)
                    print(f"Note {proof.numlist[c - 1][1:]} {frags}", file=outfile)
                    print(f"By {note.raw_justification}", file=outfile)

                if note.error_message:
                    print(note.error_message, file=outfile)
                    print("Not checked.\n", file=outfile)
                    problem_found = True
                elif "G" in note.parsed_reference or "S" in note.parsed_reference:
                    print("", file=outfile)
                elif "P" in note.parsed_reference:
                    assert infrule is not None
                    deduction_thmp = "H" in infrule.premise_list()
                    if note.parsed_reference == ["P"]:
                        if deduction_thmp:
                            print("P requires justified premises.", file=outfile)
                            print("Not checked.\n", file=outfile)
                            problem_found = True
                        elif parsed_item in infrule.premise_list():
                            print("Checked\n", file=outfile)
                        else:
                            print("Is not a premise", file=outfile)
                            print("Not checked.\n", file=outfile)
                            problem_found = True
                    elif not deduction_thmp:
                        print("P must be standalone here.", file=outfile)
                        print("Not checked.\n", file=outfile)
                        problem_found = True
                    elif self.check_premise_with_ref(
                        proof,
                        parsed_item,
                        note.parsed_reference,
                        infrule,
                        proof.given_varlist[c - 1],
                    ):
                        print("Checked\n", file=outfile)
                    else:
                        print("Premise does not justify the inference", file=outfile)
                        print("Not checked.\n", file=outfile)
                        problem_found = True
                else:
                    released_vars = []
                    if "H" in note.parsed_reference:
                        for x in proof.given_varlist[c - 1]:
                            if x not in proof.given_varlist[c] and x not in released_vars:
                                released_vars.append(x)

                    local_goal = parsed_item
                    nb_varlist = synt.nblist(local_goal)
                    local_givens = []
                    for y in nb_varlist + proof.given_varlist[c]:
                        if y not in local_givens:
                            local_givens.append(y)
                    localvars = note.varlist[:]
                    for x in proof.given_varlist[c]:
                        if x not in localvars:
                            localvars.append(x)

                    match_found = self.search_with_ref(
                        proof,
                        local_goal,
                        note.parsed_reference,
                        localvars,
                        local_givens,
                        released_vars,
                    )
                    if match_found:
                        self.reportcheck(match_found, outfile)
                        if self.options.tracing:
                            note.inference_rule = match_found
                    else:
                        print("Not checked.\n", file=outfile)
                        problem_found = True
            else:
                varlist = note.varlist
                chain = note.chain
                print(f"Note {proof.numlist[c - 1][1:]}", file=outfile)
                for link_idx, link in enumerate(chain, start=1):
                    print(f"Line {link_idx}    ", end=" ", file=outfile)
                    for j, frag in enumerate(link.textfragments):
                        if j != 0:
                            print("                  ", end=" ", file=outfile)
                        print(frag, end=" ", file=outfile)
                    print("", file=outfile)
                    print(f"By   {link.raw_justification}", file=outfile)

                    if link.error_message:
                        print(link.error_message, file=outfile)
                        print("Not checked.", file=outfile)
                        problem_found = True
                    else:
                        deepstep = prop.reduce(prop.deep(link.delta_goal), self.reductionlist)
                        takenvars = varlist[:]
                        local_givens = takenvars[:]
                        for x in proof.given_varlist[c]:
                            if x not in local_givens:
                                local_givens.append(x)
                            if x not in takenvars:
                                takenvars.append(x)

                        match_found = self.search_with_ref(
                            proof, deepstep, link.parsed_reference, takenvars, local_givens
                        )
                        match_list = []
                        transitivity_ok = True
                        for tran_inst in link.sigma_goals:
                            transitivity_match = self.search_transitive_rules(
                                tran_inst, takenvars, local_givens, outfile
                            )
                            if not transitivity_match:
                                transitivity_ok = False
                                break
                            match_list.append(transitivity_match)

                        if match_found and transitivity_ok:
                            self.reportcheck(match_found, outfile)
                            if self.options.multiline and match_list:
                                print("Transitivity:", file=outfile)
                                for match in match_list:
                                    self.reportcheck(match, outfile)
                        elif match_found:
                            self.reportcheck(match_found, outfile)
                            print("But transitivity not checked.\n", file=outfile)
                            problem_found = True
                        else:
                            print("Not checked.\n", file=outfile)
                            problem_found = True

        if self.options.tracing:
            problem_found = (
                self._run_tracing(proof, note_list, line_num, infrule, outfile) or problem_found
            )

        if problem_found:
            print("Proof Not checked.\n", file=outfile)
        else:
            print("Proof checked.\n", file=outfile)

        for unused in proof.unused_notes:
            print(f"Unused note: {unused}", file=outfile)

        return ProofCheckResult(
            ref=proof.ref,
            passed=not problem_found,
            is_derivation=proof.ref.isdigit(),
            output=outfile.getvalue(),
        )

    def _run_tracing(
        self,
        proof: Any,
        note_list: list[Any],
        line_num: int | None,
        infrule: Any,
        outfile: io.StringIO,
    ) -> bool:
        problem_found = False
        trace_options = []
        for c, note in enumerate(note_list, start=1):
            parsed_reference = note.parsed_reference
            if "P" in parsed_reference:
                choice_item = [[proof.numlist[c - 1], p] for p in parsed_reference[1::2]]
                if not choice_item:
                    choice_item.append([proof.numlist[c - 1], proof.numlist[c - 1]])
                trace_options.append(choice_item)

        for trace_option in itertools.product(*trace_options):
            trace_choice = dict(trace_option)
            for c, note in enumerate(note_list, start=1):
                relevance_check = True
                parsed_reference = note.parsed_reference
                if "H" in parsed_reference:
                    i = parsed_reference.index("H")
                    premise_set = set(parsed_reference[i + 1 :])
                    for p in parsed_reference:
                        if p == "H":
                            break
                        if p == ",":
                            continue
                        if isinstance(p, str) and p[0] == ".":
                            anc = self.ancestors(proof, proof.note_num_consec[p], trace_choice)
                            if isinstance(anc, str):
                                raise CheckError(anc)
                            ancestor_set = eval("".join(anc))
                            if not (ancestor_set & premise_set):
                                for v in premise_set:
                                    print(f"Premise: {v} not used by {p}", file=outfile)
                                relevance_check = False
                                if c == len(note_list):
                                    print("Relevance check failed for QED.", file=outfile)
                                else:
                                    print(
                                        f"Relevance check failed for note {proof.numlist[c - 1][1:]}",
                                        file=outfile,
                                    )
                                problem_found = True
                if relevance_check:
                    print("Relevance check passed.", file=outfile)
                print("", file=outfile)

        if line_num is not None:
            y = self.ancestors(proof, len(note_list), [])
            if isinstance(y, list):
                ancestor_string_list = y
            else:
                print(y, file=outfile)
                ancestor_string_list = []
                problem_found = True

            trace_list: list[Any] = []
            assert infrule is not None
            if "H" in infrule.body:
                i = infrule.body.index("H")
                j = infrule.body.index("\\C")
                trace_list = ["("]
                for k in range(i):
                    trace_list.append("&" if infrule.body[k] == "," else k)
                trace_list.append("-")
                for k in range(i + 1, j):
                    trace_list.append("-" if infrule.body[k] == "," else k)
                trace_list.append(")")
            else:
                for x in ancestor_string_list:
                    prancenotem = pattern.prancenote.match(x)
                    if prancenotem:
                        notenum = prancenotem.group(1)
                        idx = proof.note_num_consec[notenum]
                        try:
                            trace_list.append(
                                infrule.premise_list().index(note_list[idx - 1].parsed_item)
                            )
                        except ValueError:
                            if "G" in note_list[idx - 1].parsed_reference:
                                trace_list.append("set()")
                            else:
                                raise CheckError(
                                    f"Could not map premise note {notenum} to inference rule."
                                ) from None
                    else:
                        trace_list.append(x)

            if not trace_list:
                raise CheckError("No tracing function could be computed.")
            self.premise_trace_function[(self.filename, line_num)] = simplify_trace(trace_list)

        return problem_found


def check_proofs(
    file_arg: str | Path,
    target: str = ".",
    options: CheckOptions | None = None,
) -> CheckSummary:
    """Check one or more proofs in a ProofCheck `.tex` document.

    Automatically parses the document (and any dependencies) if `.pfs`/`.dfs` are missing
    or out of date.
    """
    opts = options or CheckOptions()
    stem = resolve_document_stem(file_arg)
    tex_path = stem.with_suffix(".tex")
    if not tex_path.is_file():
        raise CheckError(f"File not found: {tex_path}")

    doc_dir = tex_path.parent
    set_search_dirs([doc_dir])

    pfs_path = stem.with_suffix(".pfs")
    dfs_path = stem.with_suffix(".dfs")

    if (
        not pfs_path.is_file()
        or not dfs_path.is_file()
        or tex_path.stat().st_mtime > pfs_path.stat().st_mtime
    ):
        try:
            parse_result = parse_document(tex_path, quiet=True)
            # If new definitions were created on a fresh .dfs, run a second parse pass
            # so any self-referential definitions are fully indexed.
            if parse_result.created_dfs and parse_result.new_definitions > 0:
                parse_document(tex_path, quiet=True)
        except ParseError as exc:
            raise CheckError(f"Parse error: {exc}") from exc

    try:
        with pfs_path.open("rb") as fh:
            doc = pickle.load(fh)
    except Exception as exc:
        raise CheckError(f"Error loading {pfs_path}: {exc}") from exc

    try:
        with dfs_path.open("rb") as fh:
            syntdb = pickle.load(fh)
    except Exception as exc:
        raise CheckError(f"Error loading {dfs_path}: {exc}") from exc

    if len(syntdb) < synt.MD_LEN:
        raise CheckError(f"Obsolete .dfs file: {dfs_path}. Re-run `proofcheck parse`.")

    synt.mathdb = syntdb

    premise_trace_function: dict[Any, Any] = {}
    trc_path = stem.with_suffix(".trc")
    if opts.tracing:
        if not trc_path.is_file():
            raise CheckError(f"Tracing requires '{trc_path}', which was not found.")
        try:
            with trc_path.open("rb") as fh:
                premise_trace_function = pickle.load(fh)
        except Exception as exc:
            raise CheckError(f"Error reading {trc_path}: {exc}") from exc

    # Load reductions and inference rules
    prop.nreductionlist = prop.getrules(syntdb[synt.MD_NREDFILE], raw=True)
    reductionlist = prop.getrules(syntdb[synt.MD_REDFILE])

    if opts.rules_file:
        rfile = opts.rules_file if opts.rules_file.endswith(".tex") else f"{opts.rules_file}.tex"
        rulefilelist = [rfile]
    elif syntdb[synt.MD_RFILE]:
        rulefilelist = syntdb[synt.MD_RFILE]
    else:
        rulefilelist = [tex_path.name]

    rulelist = prop.getrules(rulefilelist, opts.line_num)
    if not rulelist:
        raise CheckError("No inference rules found.")

    # Select target proof(s)
    proof_list = [x.strip() for x in doc.proofnumlist]
    single_target = False
    if target in proof_list:
        selected_refs = [target]
        single_target = True
    else:
        try:
            selector = re.compile(target)
        except re.error as exc:
            raise CheckError(f"Invalid pattern '{target}': {exc}") from exc
        selected_refs = [x for x in doc.proofnumlist if selector.match(x)]
        if not selected_refs:
            raise CheckError(f"No proof or derivation matching '{target}' in {tex_path.name}.")

    # Gather internal & external theorem references
    needed_basic_refnums: set[str] = set()
    needed_prop_refnums: set[str] = set()
    for ref in selected_refs:
        needed_basic_refnums |= doc.proofdict[ref].basic_refnums
        needed_prop_refnums |= doc.proofdict[ref].prop_refnums

    missing_refnums: list[str] = []
    for r in needed_prop_refnums:
        p = doc.propdict.get(r)
        if p is None:
            missing_refnums.append(r)
        else:
            wp = p[2]
            doc.prop_ref[r] = [wp, synt.varlist(wp)]

    if missing_refnums:
        label = "Missing reference" if len(missing_refnums) == 1 else "Missing references"
        raise CheckError(f"{label}: {', '.join(missing_refnums)}")

    file_refkeys: set[str] = set()
    for r in needed_basic_refnums:
        outfilerefm = pattern.outfileref.match(r)
        if r[0] == "0":
            file_refkeys.add("0")
        elif outfilerefm:
            file_refkeys.add(outfilerefm.group(4))

    checker = _ProofChecker(
        tex_path=tex_path,
        doc=doc,
        syntdb=syntdb,
        rulelist=rulelist,
        reductionlist=reductionlist,
        options=opts,
        premise_trace_function=premise_trace_function,
    )

    for fk in file_refkeys:
        refnums: list[str] = []
        for gk in needed_basic_refnums:
            if fk == "0":
                if gk.startswith("0"):
                    refnums.append(gk)
            else:
                outfilerefm = pattern.outfileref.match(gk)
                if outfilerefm and fk == outfilerefm.group(4):
                    refnums.append(outfilerefm.group(1))
        checker.fetch_external_refs(fk, refnums)

    for ref in selected_refs:
        checker.prep(doc.proofdict[ref])

    results = [checker.check_one(doc.proofdict[ref]) for ref in selected_refs]

    if opts.tracing:
        with trc_path.open("wb") as fh:
            pickle.dump(checker.premise_trace_function, fh)

    return CheckSummary(tex_path=tex_path, results=results, single_target=single_target)
