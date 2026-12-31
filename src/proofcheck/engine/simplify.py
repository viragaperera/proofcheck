"""Simplification of relevance-logic premise tracer expressions."""

from __future__ import annotations

from typing import Any


def simplify(expr: list[Any]) -> list[Any]:
    """Simplify a flat parenthesized tracer expression."""
    return flatten(stratasimp(stratify(expr)))


def stratasimp(expr: Any) -> Any:
    if not isinstance(expr, list):
        return expr
    simplified = [stratasimp(item) for item in expr]
    next_simplified = stratumsimp(simplified)
    while next_simplified != simplified:
        simplified = next_simplified
        next_simplified = stratumsimp(simplified)
    return simplified


def binexpr(termset: list[Any], operator: str) -> list[Any]:
    retlist: list[Any] = ["("]
    for item in termset:
        retlist.extend([item, operator])
    retlist.pop()
    retlist.append(")")
    return retlist


def noduples(items: list[Any]) -> list[Any]:
    result: list[Any] = []
    for item in items:
        if item not in result:
            result.append(item)
    return result


def stratumsimp(expr: Any) -> Any:
    if not isinstance(expr, list):
        return expr
    if len(expr) == 1:
        return expr
    if len(expr) == 3 and expr[0] == "(" and expr[-1] == ")":
        return expr[1]
    if all(t == "&" for t in expr[2:-2:2]) and "set()" in expr:
        return "set()"
    if all(t == "&" for t in expr[2:-2:2]) and len(noduples(expr[1:-1:2])) < len(expr[1:-1:2]):
        return binexpr(noduples(expr[1:-1:2]), "&")
    if all(t == "|" for t in expr[2:-2:2]) and "set()" in expr:
        y = list(expr[1:-1:2])
        y.remove("set()")
        return binexpr(y, "|")
    if all(t == "|" for t in expr[2:-2:2]) and len(noduples(expr[1:-1:2])) < len(expr[1:-1:2]):
        return binexpr(noduples(expr[1:-1:2]), "|")
    if all(t == "-" for t in expr[2:-2:2]) and expr[1] == "set()":
        return "set()"
    if all(t == "-" for t in expr[2:-2:2]) and all(t == "set()" for t in expr[3:-1:2]):
        return expr[1]
    return expr


def stratify(expr: list[Any], tree: list[list[Any]] | None = None) -> list[Any]:
    if tree is None:
        tree = [[]]
    if not expr:
        return tree[0]
    first, tail = expr[0], expr[1:]
    if first == "(":
        newtree = [*tree, ["("]]
    elif first == ")":
        last = [*tree[-1], ")"]
        nextlast = [*tree[-2], last]
        newtree = [*tree[:-2], nextlast]
    else:
        last = [*tree[-1], first]
        newtree = [*tree[:-1], last]
    return stratify(tail, newtree)


def flatten(expr: Any) -> list[Any]:
    if not isinstance(expr, list):
        return [expr]
    flat: list[Any] = []
    for item in expr:
        if isinstance(item, list):
            flat.extend(flatten(item))
        else:
            flat.append(item)
    return flat
