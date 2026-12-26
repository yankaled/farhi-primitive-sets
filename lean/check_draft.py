#!/usr/bin/env python3
"""Check the manuscript proof, including the original core and the new direct construction."""
from pathlib import Path
import argparse
import os
import re
import tempfile
import check_paper as paper
import verify

MODULES = {
    "UniformJumps": "uniform-new", "LaplaceProof": "laplace",
    "LayerTransfer": "layers", "AbelEstimates": "abel",
    "BinaryCells": "cells", "BinaryEstimate": "binary",
    "EndpointUpper": "endpoint", "PrimeBounds": "mertens",
    "PrimeErrors": "odd", "SharpUpper": "upper",
    "RealEuler": "real-euler", "AbelKernel": "kernel", "RealPole": "real-pole",
    "DiskHolomorphic": "disk", "SharpConstant": "sharp-wide",
    "EqualityTerms": "equality",
    "JTerms": "jterms",
    "NextThreshold": "next",
    "ContourPrimitives": "primitives",
    "CauchyTransfer": "cauchy",
    "PrincipalParts": "principal",
    "SectorBounds": "sector",
    "AuxiliarySector": "aux",
    "ComplexEuler": "cx",
    "ContinuedTerms": "terms",
    "LayerContinuation": "layercont",
    "SectorErrors": "sectorerr",
    "BetaContinuation": "betacont",
    "AsymptoticRules": "rules",
    "LayerAsymptotics": "asymptotics",
    "LayerLimits": "limits",
    "StabilityTail": "prime-tail",
    "StabilityVisits": "stability-visits",
    "StabilityArgument": "stability-result",
    "LayerConsequences": "consequences",
    "PrimeCrossing": "prime-crossing",
    "ManuscriptResults": "manuscript-results",
    "DirectProof": "direct",
    "ProofRoutes": "routes",
    "ReciprocalTail": "reciprocal-tail",
    "DraftAudit": "statements",
}
ROOT = Path(__file__).resolve().parent
AUDITS = {"Audit", "Farhi.AuditCore", "PaperAudit", *MODULES}


def sources():
    ordered = paper.order() + list(MODULES)
    seen = set()
    for m in ordered:
        source = verify.stage(m).read_text()
        body = re.sub(r"(?s)/-.*?-/|--[^\n]*", "", source)
        bad = re.search(r"\b(sorryAx|sorry|admit|native_decide|implemented_by|unsafe|axiom)\b", body)
        if bad:
            raise ValueError(f"{m} contains {bad.group()}")
        for imp in re.findall(r"^import ([\w.]+)\s*$", body, re.M):
            if not imp.startswith("Mathlib") and imp != "Lean.Util.CollectAxioms" and imp not in seen:
                raise ValueError(f"{m} imports {imp} out of order")
        if m in MODULES and m not in {"DraftAudit", "ProofRoutes"}:
            expected = []
            namespace = []
            for line in body.splitlines():
                if line.startswith("namespace "):
                    namespace.append(line.split()[1])
                elif line.startswith("end "):
                    namespace.pop()
                elif line.startswith(("theorem ", "lemma ")):
                    expected.append(".".join(namespace+[line.split()[1]]))
            reported = re.findall(r"^#print axioms ([\w.]+)$", body, re.M)
            if not expected or sorted(expected) != sorted(reported):
                raise ValueError(f"{m} omits an axiom report")
        seen.add(m)
    return ordered


def audit(text, module):
    if re.search(r"\b(?:error|warning)(?:\(.*?\))?:", text):
        raise ValueError(f"Diagnostics in {module}")
    if module == "ProofRoutes":
        if text.count("No dependency in Farhi.Paper.Chain.") != 9 or text.count("PASS combined result excludes") != 4:
            raise ValueError("Incomplete proof dependency audit")
    paper.check_report(text, module)


def check_logs():
    mods = sources()
    print(len(mods), "Lean files. Ordered source SHA256", paper.digest(mods))
    audit((ROOT/"core.log").read_text(), "Audit")
    audit((ROOT/"paper-audit.log").read_text(), "PaperAudit")
    for m, stem in MODULES.items():
        audit((ROOT/"exact"/(stem+".log")).read_text(), m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs-only", action="store_true",
                        help="Validate the saved reports. This does not run Lean.")
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    args = parser.parse_args()
    if args.logs_only:
        return check_logs()
    if Path.cwd() != ROOT:
        raise SystemExit("Run from the project directory.")
    mods = sources()
    print(len(mods), "Lean files. Ordered source SHA256", paper.digest(mods), flush=True)
    with tempfile.TemporaryDirectory(prefix="farhi-check-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs),
                   LEAN_PATH=os.pathsep.join([tmp, os.environ.get("LEAN_PATH", "")]))
        print(verify.run(["lean","--version"], env), flush=True)
        for m in mods:
            src = verify.stage(m).relative_to(ROOT)
            obj = Path(tmp)/src.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            out = verify.run(["lean", "-j", str(args.jobs), "-DwarningAsError=true",
                              "-o", str(obj), str(src)], env)
            if out.strip():
                print(out.strip(), flush=True)
            if m in AUDITS:
                audit(out, m)
            else:
                print("PASS", m, flush=True)
    print("DraftAudit prints the exact statements, the cited estimate in Appendix B and the axiom reports.")


if __name__ == "__main__":
    main()
