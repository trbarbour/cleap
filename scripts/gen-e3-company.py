#!/usr/bin/env python3
"""Writes Cleap/Bridge/E3CompanyV5.lean and E3CompanyV7.lean (doc/TASK-E3.md C4).

Each company module elaborates the source of one fresh client (step V5's, step V7's) again, with
`Cleap.Bridge.V5Client` / `Cleap.Bridge.V7Client` renamed under `Cleap.Bridge.E3Company`, in a
module that also imports unrelated examples, and checks with `#e3_check` that the census of the
copy is the census `Cleap.Bridge.E3Isolation` records for the original. One module per client: two
copies in one module would share Lean's auxiliary matchers, which two separate modules don't.
The client's own check that it imports no example module is left out of the copy (a company fails
it by construction). Run this script after a change to either client; with `--check` it fails if a
module is not what it writes (run by scripts/test-checks.sh).
"""
import os, re, sys

import lean_header

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')

# Step E4 (Fable's ruling on E4, 5): the test tree is imported module by module, as the root
# `CleapTests` lists it, without the inventory's fixtures (`fixtureModules`, Audit/Inventory.lean),
# so that the audit's job can import the company modules without the fixtures' deliberately bad
# declarations. Derived here, so `--check` fails when either list changes.
def fixtures():
    src = open(os.path.join(root, 'Audit', 'Inventory.lean')).read()
    block = src.split('def fixtureModules : List Entry := [', 1)[1].split('\n  ]', 1)[0]
    return set(re.findall(r'\(`([\w.]+),', block))

def test_tree():
    src = open(os.path.join(root, 'CleapTests.lean')).read()
    fx = fixtures()
    assert fx, 'no fixtures found in Audit/Inventory.lean'
    return [m for m in lean_header.parse(src).modules() if m not in fx]

EXAMPLES = test_tree() + [
    'Cleap.Bridge.AtomPairedGen',
    'Cleap.Bridge.OpenPaired',
    'Cleap.Bridge.CheckedPaired',
    'Cleap.Bridge.PairCheckedEx',
    'Cleap.Bridge.PairRecGen',
    'Cleap.Bridge.V2Regressions',
    'Cleap.Bridge.PairGenReg',
    'Cleap.Bridge.ClaimsTests',
    'Cleap.Bridge.B6Tests',
    'Cleap.Bridge.V7Tests',
    'Cleap.Bridge.P6Client',
]
CLIENTS = [('V5Client', 'v5'), ('V7Client', 'v7')]

IMPORT_CHECK = '-- The modules the client imports (directly or not) that hold examples or registrations: none.'

def body(name):
    src = open(os.path.join(root, 'Cleap', 'Bridge', name + '.lean')).read().split('\n')
    # The client's own imports are left out, one to a line (step I15, N3: as many lines as Lean reads imports).
    lines = [l for l in src if not l.startswith('import ')]
    imports = lean_header.parse('\n'.join(src)).modules()
    assert len(src) - len(lines) == len(imports), f'{name}: {len(src) - len(lines)} import lines, {len(imports)} imports'
    if IMPORT_CHECK in lines:
        i = lines.index(IMPORT_CHECK)
        j = i
        while lines[j].strip() != '':
            j += 1
        lines = lines[:i] + ["-- (The client's check that it imports no example module: left out of the company copy.)"] + lines[j:]
    text = '\n'.join(lines).strip('\n')
    return text.replace('Cleap.Bridge.' + name, 'Cleap.Bridge.E3Company.' + name)

counts = {'v5': 105, 'v7': 203}
ok = True
for name, rec in CLIENTS:
    out = ['import Cleap.Bridge.E3Isolation'] + ['import ' + m for m in EXAMPLES]
    out.append('''
/-!
# Cleap.Bridge.E3Company%s: step %s's client among unrelated examples (step E3.4, test C4)

doc/TASK-E3.md C4. Written by `scripts/gen-e3-company.py`; don't edit by hand. The source of
`Cleap.Bridge.%s`, with its namespace renamed under `Cleap.Bridge.E3Company`, is elaborated again
here, where the examples and regressions listed in the imports are in scope (every module of the
test tree as `CleapTests` lists it, without the fixtures, the pairing examples, and modules that register claims). After the
copy, `#e3_check` compares its census (`Cleap.Bridge.E3Census`: the hash of each type, the
instances named, the axioms) with the original's, recorded in `Cleap.Bridge.E3Isolation`. The
copy's pinned messages are the original's with the names renamed.
-/

section
''' % (name[:2], name[:2], name))
    out.append(body(name))
    out.append('\nend\n')
    out.append('/-- info: E3 census under Cleap.Bridge.E3Company.%s: %d declarations, as recorded in Cleap.Bridge.E3Isolation.%s -/'
               % (name, counts[rec], rec))
    out.append('#guard_msgs in\n#e3_check Cleap.Bridge.E3Isolation.%s in Cleap.Bridge.E3Company.%s' % (rec, name))
    text = '\n'.join(out) + '\n'
    target = os.path.join(root, 'Cleap', 'Bridge', 'E3Company%s.lean' % name[:2])
    if len(sys.argv) > 1 and sys.argv[1] == '--check':
        if not os.path.exists(target) or open(target).read() != text:
            print('check-e3-company: %s is not what scripts/gen-e3-company.py writes' % target)
            ok = False
    else:
        open(target, 'w').write(text)
if len(sys.argv) > 1 and sys.argv[1] == '--check':
    if not ok:
        sys.exit(1)
    print('check-e3-company: OK')
