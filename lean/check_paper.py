#!/usr/bin/env python3
"""Build the core and paper modules, print statements and check axiom reports.
Run from this folder with 'lake env python3 check_paper.py' after cache setup.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import tempfile
import verify

ROOT = Path(__file__).resolve().parent


def order():
    out = []
    seen = set()

    def visit(n):
        if n in out:
            return
        if n in seen:
            raise ValueError('cycle at ' + n)
        seen.add(n)
        for imp in re.findall(r'^import ((?:Farhi|Paper)[\w.]*)\s*$', verify.stage(n).read_text(), re.M):
            visit(imp)
        out.append(n)

    for n in ['Audit', 'Farhi.AuditCore', 'PaperAudit']:
        visit(n)
    required = {d + '.' + p.stem for d in ['Farhi', 'Paper'] for p in (ROOT/d).glob('*.lean')}
    if required - set(out):
        raise ValueError(f'Unreachable sources: {required - set(out)}')
    return out


def check_report(text, file):
    names = set(re.findall(r'^#print axioms ([\w.]+)$', verify.stage(file).read_text(), re.M))
    found = set(re.findall(r"'([\w.]+)' does not depend on any axioms", text))
    used = set()
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text):
        used.update(item.strip() for item in axioms.split(',') if item.strip())
        found.add(name)
    if used - verify.ALLOWED or not names or found != names:
        raise ValueError(f'{file}: missing/extra names {names ^ found}, unexpected axioms {used - verify.ALLOWED}')
    print(f'PASS {file} ({len(found)} axiom reports). Union: {sorted(used)}', flush=True)


def digest(modules):
    h = hashlib.sha256()
    for m in modules:
        p = verify.stage(m)
        h.update(str(p.relative_to(ROOT)).encode() + b'\0' + p.read_bytes() + b'\0')
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2, choices=(1, 2))
    parser.add_argument('--audit-only', type=Path, metavar='BUILD_DIR',
                        help='Read an existing build and re-run all three statement/axiom audits')
    parser.add_argument('--replay', action='store_true', help='Also replay individual modules with leanchecker')
    args = parser.parse_args()
    mods = order()
    audit = ['Audit', 'Farhi.AuditCore', 'PaperAudit']
    base = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    print(verify.run(['lean', '--version'], base).strip())
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    print('mathlib', next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib'))
    print(f'{len(mods)} Lean files. Ordered source SHA256', digest(mods))
    print('Mode:', 'audit of built objects' if args.audit_only else 'clean serial build', flush=True)
    with tempfile.TemporaryDirectory(prefix='primitive-proof-') as tmp:
        target = Path(tmp)
        build = args.audit_only.resolve() if args.audit_only else target
        env = dict(base, LEAN_PATH=os.pathsep.join([str(target), str(build), base.get('LEAN_PATH','')]))
        if args.audit_only:
            for m in mods:
                if m in audit:
                    continue
                p = verify.stage(m)
                obj = build/p.relative_to(ROOT).with_suffix('.olean')
                if not obj.is_file() or obj.stat().st_mtime_ns < p.stat().st_mtime_ns:
                    raise ValueError('Missing or older object for ' + m)
        for m in (audit if args.audit_only else mods):
            src = verify.stage(m).relative_to(ROOT)
            obj = target/src.with_suffix('.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            report = verify.run(['lean', '-j', str(args.jobs), '-DwarningAsError=true',
                '-o', str(obj), str(src)], env)
            if report.strip():
                print(report.strip(), flush=True)
            if m in audit:
                check_report(report, m)
            else:
                print('PASS', m, flush=True)
        if args.replay:
            for m in mods:
                if m in audit or '.' not in m:
                    continue
                replay = verify.run(['leanchecker','-v',m],dict(env, LEAN_NUM_THREADS='1'))
                if 'replaying '+m not in replay.splitlines():
                    raise ValueError('Missing replay for '+m)
                print('REPLAY PASS',m,flush=True)
    print('PASS. Read the printed hypotheses of claim2, claim14 and claim15.', flush=True)


if __name__ == '__main__':
    main()
