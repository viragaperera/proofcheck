"""ProofCheck: verify mathematical proofs written in TeX and LaTeX."""

from importlib.metadata import PackageNotFoundError, version

from proofcheck.services.auditor import AuditError, AuditResult, audit_theorem
from proofcheck.services.checker import (
    CheckError,
    CheckOptions,
    CheckSummary,
    ProofCheckResult,
    check_proofs,
)
from proofcheck.services.parser import ParseError, ParseResult, parse_document

try:
    __version__ = version("proofcheck")
except PackageNotFoundError:
    __version__ = "3.0.0"

__all__ = [
    "AuditError",
    "AuditResult",
    "CheckError",
    "CheckOptions",
    "CheckSummary",
    "ParseError",
    "ParseResult",
    "ProofCheckResult",
    "__version__",
    "audit_theorem",
    "check_proofs",
    "parse_document",
]
