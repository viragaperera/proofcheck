"""Regular expression patterns used by the ProofCheck parser and document scanner."""

from __future__ import annotations

import re
from re import compile

_tag = r"((\\tag\{.*\}[ \t]*)|(\\tag\*\{.*\}[ \t]*))?"
terminalpunct = compile(r"[\.\,\;\?\!]?\s*" + _tag + r"(\\label\{.*\})?\s?\Z")

terminalnoparse = compile(r"\\noparse\{.*\}\s*\Z")

TeXspacepunct = compile(r"[\\;\\,]+\s?\Z")

prancenote = compile(r"\{'(\.\d+)'\}")

insetnote = compile(r"'(\.\d+)'")

chardef = compile(r'\\mathchardef\\([A-Z,a-z]*)="([A-F,\d]*)')

chapthead = compile(r"\A\s*\\chap\W+(\d+)\..*")

latex_section = compile(r"\A\s*\\section\W.*")

latex_unit_prefix = r"\A\s*\\"
latex_unit_suffix = r"\W.*"

propnum = compile(r"\A\\(prop[a-z]?)\W+(?P<refnum>(\d+)(\.(\d+))*)[^\$0-9]*\$(.*)")

inputfile = compile(r"\s*\\input\s+((.+)\.([lt]df))")

directive = compile(r"\s*%([_A-Za-z]+:)\s+((\S*)\s*(.*?))\s*\Z")

line = compile(r"\A\s*\\line([a-z])\s*\$(.*)")

by = compile(r"\A[^\$\%]*\\By(\W.*)")

bye = compile(r"\A[^\$\%]*\\Bye(\W.*)")

# Thanks to Karl Berry for enabling this:
note = compile(r"\A[^\%]*\\note\W+(\d+)\s+([^\$]*\$)(.*)")

TeXcomment = compile(r"(?<!\\)(%)")

TeXdollar = compile(r"(?<!\\)(\$+)")

# Note: the stars must be escaped.
math_environments = [
    "math",
    "displaymath",
    "equation",
    "eqnarray",
    r"eqnarray\*",
    "align",
    r"align\*",
]
_s = r"((?<!\\)(\$+)|\\\(|\\\["
_t = r"((\.(\$+))|(?<!\\)(\$+)|\\\)|\\\]"  # Note: a period is allowed!!
_S = r"((?<!\\)%|(?<!\\)(\$+)|\\\(|\\\["
_T = r"((?<!\\)%|(?<!\\)(\$+)|\\\)|\\\]"
for _env in math_environments:
    _s += r"|\\begin{" + _env + "}"
    _S += r"|\\begin{" + _env + "}"
    _t += r"|\\end{" + _env + "}"
    _T += r"|\\end{" + _env + "}"
beginmath = compile(_s + ")")
endmath = compile(_t + ")")
beginmath_or_comment = compile(_S + ")")
endmath_or_comment = compile(_T + ")")

hwhite = compile(r"[\t ]")

leftmargin = compile(r"[\t ]*\Z|[\t ]*\\line[a-z][\t ]*\Z|[\t ]*\\hskip(\d)+pt[\t ]*\Z")

ref = compile(r"\A((\d*)(\.\d+)+)([a-z]*)(.*)")

outfileref = compile(r"\A((\d+)(\.\d+)+)([a-z]+)(.*)")

propref = compile(r"(\A|\D)((\d+)((\.\d+)+))(\Z|[^\.a-z0-9])")

noteref = compile(r"(\A|.*\D)\.(\d+)(.*)")

TeXmath = compile(r"\A\$([^\$]*)\$(.*)")

noparse = compile(r"\A[^\$]*\\noparse.*")

bvar = compile(r"z~\{(\d+)\}")

newschem = compile(r"\A\\[qw]~\{(\d+)\}~\{(\d+)\}")

gensent = compile(r"\A\\([pqr]+)var")

genschem = compile(r"\A\\([pqr]+|[uvw]+)bar(p*)")

# A Token consists of:
#   1. A sequence of digits
#   2. A punctuation mark: . < > ; / : [ ] ( + ) = - * , & { } | ^
#   3. A slashed TeX symbol: \{ \} \. \_ \& \% \# \, \> \; \!
#   4. A letter, braced group, or alphabetic control sequence, optionally
#      followed by prime sequences (\p+) and superscript/subscript decorations.
token = compile(
    r"(\s*)(\d+|"
    r"[\.<>;/:\[\]\(\+\)=\-\*\,&\{\}\|\^]|"
    r"\\[\{\._\}\&\%\#\,>;\!]|"
    r"([A-Za-z]|\{[^\{]*\}|\\[A-Za-z]+)"
    r"(?:\\p+(?![A-Za-z]))?(?:[\^_~](?:\{[^\{]*\}|\\[A-Za-z]+|[^\\]))*)(\s*)"
)

tokenn = compile(
    r"(\s*)(\d+|"
    r"[\.<>;/:\[\]\(\+\)=\-\*\,&\{\}\|\^]|"
    r"\\[\{\._\}\&\%\#\,>;\!]|"
    r"([A-Za-z]|\{[^\{]*\}|\\[A-Za-z]+)"
    r"(?:\\p+(?![A-Za-z]))?(\s*))(\s*)"
)

tokenp = compile(
    r"(\s*)(\d+|"
    r"[\.<>;/:\[\]\(\+\)=\-\*\,&\{\}\|\^\_]|"
    r"\\[\{\._\}\&\%\#\,>;\!]|"
    r"([A-Za-z]|\{[^\{]*\}|\\[A-Za-z]+)"
    r"(?:\\p+(?![A-Za-z]))?(?:[~](?:\{[^\{]*\}|\\[A-Za-z]+|[^\\]))*)(\s*)"
)

inference_rule = compile(
    r"\A\s*((\$[^\$]+\$\s*)|([SHU\;\:\!\(\)\+\-\,]+\s*))*\\C\s*(\$[^\$]+\$)\s*\Z"
)

TeX_leftdelimiter = compile(r"(\\(bigl|Bigl|biggl|Biggl|left))?(\(|\[|\\lfloor|\\lceil|\\langle)")
TeX_rightdelimiter = compile(r"(\\(bigr|Bigr|biggr|Biggr|right))?(\(|\[|\\rfloor|\\rceil|\\rangle)")

rmatchd = {
    ")": "(",
    "]": "[",
    "}": "{",
    "rfloor": "lfloor",
    "rceil": "lceil",
    "rangle": "langle",
}

rmatchp = compile(r"\)|\]|rfloor|rceil|rangle")


def rmatchf(match: re.Match[str]) -> str:
    return rmatchd[match.group(0)]


def rmatch(text: str) -> str:
    return rmatchp.sub(rmatchf, text)


puncts = compile(r"\A([^\d\s\.\$]*)(.*)")

dollar = compile(r"\A[^\$]*\$(.*)")

findsingle = compile(r"\A([^,\)\(]*)([,\)\(]+.*)")

TeX_macro = compile(r"(?<!\\)(\\[A-Za-z]+)")

nums = compile(r"(\d+)")
