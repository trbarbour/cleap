#!/usr/bin/env python3
"""Step I9, L7 (doc/TASK-I9.md): what each landing on `main` rebuilds, on two import graphs.

The rebuild set of a change is the set of modules it touches and every module that imports one of
them, directly or not. **It is an estimate, and an upper bound** (step I15, N4): Lake rebuilds no other
module, and it rebuilds fewer where an output comes out the same, or where the change stays inside a
file with a `module` header (scripts/module_experiment.py observes which). Nothing here was observed to
rebuild. This script computes the set from the import graph alone (no build), for each first-parent
commit of `main` since a date, twice:

* **before**: on the import graph of the landing's own tree, with the files the landing touched;
* **after**: on the same graph with step I9's two changes applied, the same landing otherwise.
  (1) The list is at a leaf: only modules under `Audit/` import `Cleap.Meta.Inventory` (as they import
  `Audit.Library` now). (2) `Cleap.Meta.Audit` is split: a new node `Cleap.Meta.AuditChecks` imports it,
  and each module that imported the audit imports the checks instead when it does so in the later tree
  (`--after`, default HEAD; the working tree when "WORKTREE"), or when it no longer exists there and
  isn't under `Cleap/Meta/`. An edit of `Cleap/Meta/Audit.lean` maps, hunk by hunk, to the part that
  holds the declaration the hunk was in in the later tree (a hunk outside every declaration, such as an
  import, counts as the generators' part). Comparing against the later tree's own graph instead would
  mix in the graph's growth since the landing.

Usage: scripts/rebuild-sets.py [--since 2026-12-18] [--after REV] [--landings REV...] [--touch FILE...]
  --touch FILE...: instead of landings, print the rebuild set of touching these files on the
  graph of --after (the working tree when --after is "WORKTREE"). The list goes to standard output,
  where scripts/integrate.py reads it; the word that it is an estimate goes to standard error.

Prints one line per landing (commit, before, after, the touched modules) and a summary: the number of
modules, the median of each column, and how many landings rebuild at least 250 modules.
Only Lean modules count; a change to `lakefile.toml` or `lean-toolchain` is reported as rebuilding
every module.
"""
import argparse, os, re, statistics, subprocess, sys

import lean_header

ROOT = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip()
EXCLUDED = ('.lake/', 'scripts/', '.git/')
# A change to one of these rebuilds every module.
CONFIG_FILES = ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'lists/lakefile.lean')
# Three modules that the build writes (step I43) and no tree holds: the inventory's examples, what the audit job imports, and
# the registration fixtures.
EXAMPLES = 'Audit.InventoryExamples'
AUDIT_IMPORTS = 'Cleap.Bridge.AuditAllImports'
E5_FIXTURES = 'Cleap.Bridge.E5Fixtures'
WRITER = 'Audit.InventoryMain'
ENTRY = re.compile(r'Audit/examples/[^/]+\.entry')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*'
                  r'(?:def|theorem|abbrev|structure|inductive|instance|elab|syntax|macro|register_option|initialize|class)\s+'
                  r'(?:\(name := ([^)]+)\)\s*)?("[^"]*"|[^\s:({\[]+)')


def git(*args):
    return subprocess.check_output(['git', '-C', ROOT, *args], text=True)


def module_of(path):
    return path[:-5].replace('/', '.')


def modules_touched(paths):
    """The modules whose text a change of `paths` may change: the Lean files themselves, and those that the build writes from
    the paths. An entry's reason alone leaves the audit's imports as they were; the paths can't tell, and this is an upper bound."""
    out = set()
    for p in paths:
        if p.endswith('.lean') and not p.startswith(EXCLUDED):
            out.add(module_of(p))
            if module_of(p).startswith(E5_FIXTURES + '.'):      # one that is gone has no edge of its own
                out.add(E5_FIXTURES)
        elif ENTRY.fullmatch(p):
            out |= {EXAMPLES, AUDIT_IMPORTS}
    return out


class Blobs:
    """One `git cat-file --batch` process; file contents cached by blob id."""

    def __init__(self):
        self.p = subprocess.Popen(['git', '-C', ROOT, 'cat-file', '--batch'], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE)
        self.cache = {}

    def get(self, oid):
        if oid not in self.cache:
            self.p.stdin.write((oid + '\n').encode())
            self.p.stdin.flush()
            hdr = self.p.stdout.readline().split()
            size = int(hdr[2])
            data = self.p.stdout.read(size)
            self.p.stdout.read(1)
            self.cache[oid] = data.decode('utf-8', 'replace')
        return self.cache[oid]


BLOBS = None


def tree(rev):
    """Path -> blob id of every Lean file of `rev` that counts as a module."""
    out = {}
    for l in git('ls-tree', '-r', rev).split('\n'):
        if not l:
            continue
        meta, path = l.split('\t', 1)
        if path.endswith('.lean') and not path.startswith(EXCLUDED) and os.path.basename(path) != 'lakefile.lean':
            out[path] = meta.split()[2]
    return out


def lean_files(rev):
    if rev == 'WORKTREE':
        out = []
        for d, _, fs in os.walk(ROOT):
            rel = os.path.relpath(d, ROOT)
            for f in fs:
                p = os.path.normpath(os.path.join(rel, f))
                if p.endswith('.lean') and not p.startswith(EXCLUDED) and f != 'lakefile.lean':
                    out.append(p)
        return out
    return list(tree(rev))


def read(rev, path):
    if rev == 'WORKTREE':
        with open(os.path.join(ROOT, path), encoding='utf-8') as f:
            return f.read()
    return git('show', f'{rev}:{path}')


def header_imports(text, where):
    """The modules a file imports, read as Lean reads its header; an import that isn't understood stops the run
    (step I15, N3: it was taken for the end of the header, and the edges after it were lost)."""
    try:
        return lean_header.parse(text).modules()
    except lean_header.HeaderError as e:
        sys.exit(f'rebuild-sets: {where}: {e}')


IMPORTS = {}


def example_modules(rev):
    """The modules that have an entry file, `Audit/examples/<Module>.entry`."""
    d = 'Audit/examples/'
    names = os.listdir(os.path.join(ROOT, d)) if rev == 'WORKTREE' else \
        [p[len(d):] for p in git('ls-tree', '--name-only', rev, d).split('\n') if p]
    return {n[:-len('.entry')] for n in names if n.endswith('.entry')}


def hand_list(text, name):
    """The modules of one hand list of Audit/Inventory.lean."""
    head, found, rest = text.partition(f'def {name} : List Entry := [')
    if not found:
        sys.exit(f'rebuild-sets: Audit/Inventory.lean has no list {name}')
    return set(re.findall(r'\(`([\w.]+),', rest.split('\n  ]', 1)[0]))


def add_written_modules(rev, rev_edges):
    """Adds the modules that the build writes, as `Audit.Inventory.generatedFiles` gives them (step I43)."""
    for m in list(rev_edges):
        if m.startswith(E5_FIXTURES + '.'):
            rev_edges[m].add(E5_FIXTURES)
    rev_edges['Audit.Library'].add(EXAMPLES)
    text = read(rev, 'Audit/Inventory.lean')
    # What imports the audit isn't audited: `aboveAudit`, `auditJobs` and the list itself.
    skip = closure(rev_edges, [AUDIT_IMPORTS]) | hand_list(text, 'fixtureModules') | hand_list(text, 'separateModules')
    for m in (example_modules(rev) - skip) & set(rev_edges):
        rev_edges[m].add(AUDIT_IMPORTS)


def graph(rev):
    """Module -> the modules that import it (reverse edges), over the modules of `rev`."""
    global BLOBS
    if rev == 'WORKTREE':
        items = [(p, None) for p in lean_files(rev)]
    else:
        BLOBS = BLOBS or Blobs()
        items = list(tree(rev).items())
    mods = {module_of(p) for p, _ in items}
    # In a tree from before step I43 the three are files like any other.
    written = {EXAMPLES, E5_FIXTURES, AUDIT_IMPORTS} - mods if 'Audit.InventoryAll' in mods else set()
    mods |= written
    rev_edges = {m: set() for m in mods}
    for p, oid in items:
        m = module_of(p)
        if oid is None:
            imps = header_imports(read(rev, p), p)
        else:
            if oid not in IMPORTS:
                IMPORTS[oid] = header_imports(BLOBS.get(oid), f'{p} ({rev})')
            imps = IMPORTS[oid]
        for i in imps:
            if i in mods:
                rev_edges[i].add(m)
    if written:
        add_written_modules(rev, rev_edges)
    return rev_edges


def closure(rev_edges, start):
    seen = set()
    todo = [m for m in start if m in rev_edges]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo.extend(rev_edges[m] - seen)
    return seen


def rebuilt(rev_edges, start):
    """The rebuild set of `start`. When the program that writes the three modules is in it, their texts may change too. No
    module depends on that program by an import, so this isn't in the graph, where import-bounds.py would report it."""
    out = closure(rev_edges, start)
    if WRITER in out and 'Audit.InventoryAll' in rev_edges:      # a tree from before the step has them as files
        out |= closure(rev_edges, [EXAMPLES, AUDIT_IMPORTS, E5_FIXTURES])
    return out


def decl_at(lines, k):
    """The declaration (name) enclosing 1-based line k of a file, or None."""
    for j in range(min(k, len(lines)) - 1, -1, -1):
        m = DECL.match(lines[j])
        if m:
            return (m.group(1) or m.group(2)).strip()
    return None


def decl_names(text):
    return {(m.group(1) or m.group(2)).strip() for m in (DECL.match(l) for l in text.split('\n')) if m}


def audit_targets(parent, rev, after):
    """Where each hunk of a landing's edit of Cleap/Meta/Audit.lean lives in the later tree."""
    old = read(parent, 'Cleap/Meta/Audit.lean').split('\n')
    try:
        checks = decl_names(read(after, 'Cleap/Meta/AuditChecks.lean'))
    except subprocess.CalledProcessError:
        checks = set()
    out = set()
    diff = git('diff', '-U0', parent, rev, '--', 'Cleap/Meta/Audit.lean')
    for h in re.finditer(r'^@@ -(\d+)(?:,(\d+))? ', diff, re.M):
        start, n = int(h.group(1)), int(h.group(2) or '1')
        for k in range(max(start, 1), max(start, 1) + max(n, 1)):
            d = decl_at(old, k)
            out.add('Cleap.Meta.AuditChecks' if d in checks else 'Cleap.Meta.Audit')
    return out or {'Cleap.Meta.Audit'}


def landings(since):
    # A bare date means its midnight UTC: git would otherwise fill in the current time of day,
    # and the window would move with the clock.
    if re.fullmatch(r'\d{4}-\d{2}-\d{2}', since):
        since += ' 00:00:00 +0000'
    lines = git('log', '--first-parent', '--format=%H %P', f'--since={since}', 'origin/main').split('\n')
    out = []
    for l in lines:
        if not l.strip():
            continue
        h, *ps = l.split()
        out.append((h, ps[0] if ps else None))
    return list(reversed(out))


def touched(parent, rev):
    return [p for p in git('diff', '--name-only', parent, rev).split('\n') if p]


def importers_of(rev, target):
    """The modules of `rev` whose header imports `target`."""
    out = []
    for p in lean_files(rev):
        imps = header_imports(read(rev, p), p) if rev == 'WORKTREE' else None
        if imps is None:
            continue
        if target in imps:
            out.append((module_of(p), imps))
    if rev != 'WORKTREE':
        global BLOBS
        BLOBS = BLOBS or Blobs()
        for p, oid in tree(rev).items():
            if oid not in IMPORTS:
                IMPORTS[oid] = header_imports(BLOBS.get(oid), f'{p} ({rev})')
            if target in IMPORTS[oid]:
                out.append((module_of(p), IMPORTS[oid]))
    return out


def transformed(g, checks_importers, later_mods):
    """The reverse graph `g` with step I9's two changes (see the module docstring)."""
    g2 = {m: set(rs) for m, rs in g.items()}
    inv = 'Cleap.Meta.Inventory'
    if inv in g2:
        g2[inv] = {r for r in g2[inv] if r.startswith('Audit.')}
    aud = 'Cleap.Meta.Audit'
    if aud in g2:
        chk = 'Cleap.Meta.AuditChecks'
        to_checks = {r for r in g2[aud]
                     if r in checks_importers or (r not in later_mods and not r.startswith('Cleap.Meta.'))}
        g2[chk] = to_checks
        g2[aud] = (g2[aud] - to_checks) | {chk}
    return g2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--since', default='2026-12-18')
    ap.add_argument('--after', default='HEAD')
    ap.add_argument('--touch', nargs='*')
    ap.add_argument('--marginal', type=int, default=0, metavar='N',
                    help='also print the N modules whose cut alone drops the most large landings')
    args = ap.parse_args()
    print('rebuild-sets: an estimate from the import graph (at most these modules); nothing was built', file=sys.stderr)
    after_g = graph(args.after)
    if args.touch is not None:
        if any(p in CONFIG_FILES for p in args.touch):
            print(f'{len(after_g)} of {len(after_g)} modules (build configuration)')
            return
        s = rebuilt(after_g, modules_touched(args.touch))
        print(f'{len(s)} of {len(after_g)} modules')
        for m in sorted(s):
            print(' ', m)
        return
    checks_importers = {m for m, imps in importers_of(args.after, 'Cleap.Meta.AuditChecks')}
    later_mods = set(after_g)
    rows = []
    details = []
    for h, parent in landings(args.since):
        if parent is None:
            continue
        files = touched(parent, h)
        if any(p in CONFIG_FILES for p in files):
            g = graph(h)
            rows.append((h, len(g), len(g), 'build configuration'))
            details.append((g, None))
            continue
        lean = modules_touched(files)
        if not lean:
            continue
        g = graph(h)
        before = rebuilt(g, lean)
        g2 = transformed(g, checks_importers, later_mods)
        start = set()
        for m in lean:
            if m == 'Cleap.Meta.Audit' and 'Cleap.Meta.AuditChecks' in g2:
                start |= audit_targets(parent, h, args.after)
            else:
                start.add(m)
        after = rebuilt(g2, start)
        rows.append((h, len(before), len(after), ' '.join(sorted(lean))[:100]))
        details.append((g2, start))
    print(f'{"landing":10} {"before":>6} {"after":>6}  touched')
    for h, b, a, t in rows:
        print(f'{h[:10]} {b:6} {a:6}  {t}')
    if rows:
        bs, as_ = [r[1] for r in rows], [r[2] for r in rows]
        print(f'\n{len(rows)} code landings since {args.since}')
        print(f'median rebuild set: before {statistics.median(bs)}, after {statistics.median(as_)}')
        print(f'at least 250 modules: before {sum(b >= 250 for b in bs)}, after {sum(a >= 250 for a in as_)}')
    if args.marginal and rows:
        marginal(details, args.marginal)


def marginal(details, top):
    """For each touched module: how many landings of at least 250 modules (after) drop below 250 if
    that module alone stopped propagating (it rebuilds, its importers don't on its account); and the
    best pair. A change to the build configuration is never counted as dropping."""
    big = [(g, st) for g, st in details if st is not None and len(rebuilt(g, st)) >= 250]
    cands = sorted({m for _, st in big for m in st})

    def size(g, st, cut):
        return len(rebuilt(g, [m for m in st if m not in cut]) | (set(st) & cut))

    single = []
    for m in cands:
        single.append((sum(size(g, st, {m}) < 250 for g, st in big), m))
    single.sort(reverse=True)
    print(f'\nmarginal: {len(big)} landings of at least 250 modules after; dropping below 250 if one module stopped propagating:')
    for n, m in single[:top]:
        print(f'  {n:3}  {m}')
    heads = [m for _, m in single[:top]]
    best = max(((sum(size(g, st, {a, b}) < 250 for g, st in big), a, b)
                for i, a in enumerate(heads) for b in heads[i + 1:]), default=None)
    if best:
        print(f'  best pair among them: {best[1]} and {best[2]}: {best[0]}')


if __name__ == '__main__':
    sys.exit(main())
