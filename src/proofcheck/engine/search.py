"""Inference rule search and unification matching."""

from __future__ import annotations

from typing import Any

from . import synt
from .unify import main_unifier

fixed_variables = [
    "a",
    "b",
    "c",
    "d",
    "e",
    "\\ovar",
    "\\q^{1}_{0}",
    "\\q^{2}_{0}",
    "\\v^{1}_{0}",
    "\\v^{2}_{0}",
]


class Match:
    """Result of matching a proof step against an inference rule."""

    def __init__(self, subst: dict[str, Any], caseflags: int) -> None:
        self.subst = subst
        self.rulesubst: list[Any] = []
        self.caseflags = hex(caseflags)
        self.inferencerule: Any = []
        self.tracefun: Any = None
        self.relvcheck: Any = None
        self.rulefile: str = ""
        self.linenum: int = 0

    def __str__(self) -> str:
        return "".join(f"{k} : {v}\n" for k, v in self.subst.items())


def search_rules(
    conclusion: Any,
    premises: list[Any],
    signature: list[str],
    takenvars: list[str],
    localfixedvars: list[str],
    linemax: int | None = None,
    rules: list[Any] | None = None,
    debug_flag: bool = False,
) -> Match | int:
    """Search `rules` for a rule whose signature and formulas unify with the step."""
    if not rules:
        return 0

    save_varnum = synt.newvarnum
    takenvars_copy = takenvars[:]

    for rule in rules:
        if linemax and rule.linenum > linemax:
            break
        synt.newvarnum = save_varnum
        takenvars = takenvars_copy[:]
        rule_sig = rule.signature
        vdash_spot = rule_sig.index("\\C")
        rule_hyp_list = rule.body[:vdash_spot]
        if len(rule_hyp_list) != len(signature):
            continue

        punct_mismatch = True
        for i, x in enumerate(signature):
            if x == rule_sig[i]:
                pass
            elif x in synt.reference_punctuator_list:
                break
            elif rule_sig[i] in synt.reference_punctuator_list:
                break
        else:
            punct_mismatch = False
        if punct_mismatch:
            continue

        for x in rule.allvars:
            if x in takenvars:
                freshvarsub = synt.freshsub(rule.allvars, takenvars)
                r = synt.subst(freshvarsub[0], freshvarsub[1], rule.body)
                break
        else:
            r = rule.body
            freshvarsub = []

        goals = [conclusion for _ in range(len(rule.body) - vdash_spot - 1)]
        instance = premises + goals

        rulefixedvars = []
        for y in rule.allvars:
            if y in fixed_variables:
                if freshvarsub:
                    rulefixedvars.append(synt.subst(freshvarsub[0], freshvarsub[1], y))
                else:
                    rulefixedvars.append(y)

        form = []
        for i in range(len(rule_sig)):
            if rule_sig[i] == "$":
                if r[i][0][0] in [10, 11]:
                    form.append(r[i][1])
                else:
                    form.append(r[i])

        rulem = main_unifier(form, instance, localfixedvars + rulefixedvars, debug_flag)
        if rulem:
            match_found = Match(rulem[1], rulem[0])
            match_found.inferencerule = rule
            match_found.rulesubst = freshvarsub
            match_found.rulefile = rule.filename
            match_found.linenum = rule.linenum
            return match_found

    return 0
