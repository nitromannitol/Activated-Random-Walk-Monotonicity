#!/usr/bin/env python3
"""Require one axiom report for each of the eight theorems, listing only the three standard axioms.
Usage: check_axioms.py <log of ArwMonotonicityAudit/Axioms.lean>"""
import pathlib
import re
import sys

expected = {'ArwMonotonicity.' + n for n in (
    'lawIsProbability', 'restrictAdmissible', 'inputMonotonicity', 'domainMonotonicity',
    'wiredSampling', 'gridAdmissible', 'wiredDomination', 'wiredLimit')}
standard = {'propext', 'Classical.choice', 'Quot.sound'}
text = pathlib.Path(sys.argv[1]).read_text()
seen = {}
for name, axioms in re.findall(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", text, re.M):
    if name in seen:
        sys.exit('repeated report: ' + name)
    seen[name] = {a.strip() for a in axioms.split(',') if a.strip()}
for name in re.findall(r"^'([^\n]+?)' does not depend on any axioms", text, re.M):
    seen[name] = set()
if set(seen) != expected:
    sys.exit(f'missing: {sorted(expected - set(seen))}; unexpected: {sorted(set(seen) - expected)}')
bad = {name: sorted(a - standard) for name, a in seen.items() if a - standard}
if bad:
    sys.exit(f'other axioms: {bad}')
print(f'{len(seen)} theorems use only propext, Classical.choice and Quot.sound.')
