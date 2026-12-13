#!/usr/bin/env python3
"""Serial, clean verification of the Farhi modules. Requires Python 3.10+ and Lake."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def stage(name: str) -> Path:
    return ROOT.joinpath(*name.split(".")).with_suffix(".lean")


def topo(targets: list[str]) -> list[str]:
    ordered: list[str] = []
    active: set[str] = set()

    def visit(name: str) -> None:
        if name in ordered:
            return
        if name in active:
            raise ValueError(f"cyclic imports at {name}")
        active.add(name)
        for imp in re.findall(r"^import (Farhi[\w.]*)\s*$", stage(name).read_text(), re.M):
            visit(imp)
        active.remove(name)
        ordered.append(name)

    for root in targets:
        visit(root)
    return ordered


def check_audit(text: str, name: str) -> None:
    expected = set(re.findall(r"^#print axioms ([\w.]+)$", stage(name).read_text(), re.M))
    found = {}
    for theorem, raw in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text):
        used = {item.strip() for item in raw.split(",") if item.strip()}
        if not used <= ALLOWED:
            raise RuntimeError(f"unexpected axioms for {theorem}: {used - ALLOWED}")
        found[theorem] = used
    if not expected or expected != set(found):
        raise RuntimeError(f"incomplete axiom audit, missing {expected - set(found)}")
    print(f"PASS {name} axiom audit ({len(found)} declarations)", flush=True)


def run(cmd: list[str], env: dict[str, str]) -> str:
    p = subprocess.run(cmd, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        raise SystemExit(f"{cmd} failed with code {p.returncode}")
    return p.stdout


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core", action="store_true", help="check just Theorem 1 and its axiom audit")
    ap.add_argument("--no-replay", action="store_true", help="skip the extra leanchecker pass")
    ap.add_argument("--jobs", type=int, default=2, choices=[1, 2], help="threads in a single Lean process")
    options = ap.parse_args()
    start = time.monotonic()
    targets = ["Farhi.AuditCore"] if options.core else ["Audit", "Farhi.AuditCore"]
    order = topo(targets)
    if not options.core:
        extra = {f"Farhi.{p.stem}" for p in (ROOT/"Farhi").glob("*.lean")} - set(order)
        if extra:
            raise SystemExit(f"unreachable modules: {extra}")
    base = dict(os.environ, LEAN_NUM_THREADS=str(options.jobs))
    print(run(["lean", "--version"], base).strip())
    manifest = json.loads((ROOT/"lake-manifest.json").read_text())
    print("mathlib", next(x["rev"] for x in manifest["packages"] if x["name"] == "mathlib"))
    print(f"Fresh serial build of {len(order)} files. Lean threads: {options.jobs}.", flush=True)
    lake_path = run(["lake", "env", "printenv", "LEAN_PATH"], base).strip().splitlines()[-1]
    with tempfile.TemporaryDirectory(prefix="farhi-verify-") as out:
        build = Path(out)
        (build/"Farhi").mkdir()
        env = dict(base, LEAN_PATH=out + os.pathsep + lake_path)
        sources = hashlib.sha256()
        for idx, name in enumerate(order, 1):
            path = stage(name).relative_to(ROOT)
            data = stage(name).read_bytes()
            sources.update(str(path).encode() + b"\0" + data + b"\0")
            tick = time.monotonic()
            result = run(["lean", "-j", str(options.jobs), "-DwarningAsError=true",
                          "-o", str(build/path.with_suffix(".olean")), str(path)], env)
            print(f"[{idx:02}/{len(order)}] PASS {name} ({time.monotonic()-tick:.1f}s)", flush=True)
            if result.strip():
                print(result.strip(), flush=True)
            if name in {"Farhi.AuditCore", "Audit"}:
                check_audit(result, name)
        print("Ordered Lean source SHA256", sources.hexdigest(), flush=True)
        if not options.no_replay:
            # A single exact leaf target per invocation avoids concurrent replays.
            modules = [m for m in order if m.startswith("Farhi.")]
            print(f"Replaying {len(modules)} modules against their imports", flush=True)
            for idx, name in enumerate(modules, 1):
                output = run(["leanchecker", "-v", name], dict(env, LEAN_NUM_THREADS="1"))
                if f"replaying {name}" not in output.splitlines():
                    raise SystemExit(f"missing replay for {name}: {output}")
                print(f"[{idx:02}/{len(modules)}] REPLAY PASS {name}", flush=True)
    print(f"PASS in {time.monotonic()-start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
