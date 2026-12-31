#!/usr/bin/env python3
"""Step REP185A: the certificates in Cleap/Tests/REP185AData.lean.

Usage: certificates.py SEARCH TABLES > DATA, where these are the compiled scripts/rep151b/search.rs and
scripts/rep185a/tables.rs. Nothing relies on this program: the kernel checks what it writes.
Letters are 0 to 6, a pattern has one mask for each letter (bit i: the i-th absent list has it), and mask 7 is a
field of all three lists. See doc/reports/REPORT-REP185A.md.
"""
import itertools, subprocess, sys, textwrap
from collections import Counter
from functools import lru_cache

SEARCH, TABLES = sys.argv[1:3]
LETTERS = range(7)
CLASSES = [  # one pattern of each of the 30 classes, the fields of all lists first
    (0, 1, 1, 2, 2, 4, 4),
    (7, 0, 0, 0, 1, 2, 4), (7, 0, 1, 1, 1, 2, 4), (7, 1, 1, 1, 1, 2, 4), (7, 1, 1, 1, 1, 2, 6), (7, 1, 1, 1, 1, 6, 6), (7, 3, 3, 5, 5, 6, 6),
    (7, 7, 0, 0, 0, 1, 2), (7, 7, 0, 1, 1, 1, 6), (7, 7, 1, 1, 1, 1, 6), (7, 7, 1, 1, 1, 6, 6), (7, 7, 1, 3, 5, 6, 6), (7, 7, 3, 3, 5, 5, 6),
    *[(7, 7, 7, *q) for q in [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (0, 1, 2, 4), (1, 1, 2, 4),
      (0, 1, 1, 6), (1, 1, 1, 6), (1, 1, 2, 6), (1, 1, 6, 6), (0, 3, 5, 6), (1, 2, 5, 6), (1, 3, 6, 6), (1, 3, 5, 6), (3, 3, 5, 6), (3, 3, 5, 5)]]]

# --- words ---

def words(k):
    out = []
    def grow(w):
        out.append(w)
        for x in range(k):
            if x not in w: grow((*w, x))
    grow(())
    return out

WORDS = {k: words(k) for k in (3, 4, 5, 6)}
NUMBER = {k: {w: i for i, w in enumerate(ws)} for k, ws in WORDS.items()}
SINGLES = frozenset((x,) for x in LETTERS)

def name(t, p, back=False):
    """The words with p[x] for the letter x, backwards if asked."""
    return frozenset(tuple(p[x] for x in (w[::-1] if back else w)) for w in t)

def inserts(m, u): return [u] + [u[:i] + (m,) + u[i:] for i in range(len(u) + 1)]

# --- all tables without extra lists that have some words, as step REP72 searches them ---

@lru_cache(None)
def tables(k, known):
    """(certificate, tables)."""
    line = f"{k} | " + " ".join(str(NUMBER[k][w]) for w in sorted(known))
    cert, *sols = [[int(x) for x in part.split()] for part in subprocess.run([TABLES, '150'], input=line, capture_output=True, text=True, check=True).stdout.split("|")]
    return cert, [frozenset(WORDS[k][i] for i in s) for s in sols if s]

# --- states: words that a table has, up to names ---

class State:
    def __init__(self, key, words): self.key, self.words, self.names, self.ways, self.lessons = key, frozenset(words) | SINGLES, None, [], []

def symmetries(t, fixed):
    """Names p that keep the words, and with them the set of the first `fixed` letters."""
    out = []
    for a in itertools.permutations(range(fixed)):
        for b in itertools.permutations(range(fixed, 7)):
            for back in (False, True):
                if name(t, a + b, back) == t: out.append((a + b, back))
    return out

def facet(state, letters):
    """The tables on some of the letters: certificate, and for each the words of the state with these."""
    place = {x: i for i, x in enumerate(letters)}
    known = frozenset(tuple(place[x] for x in w) for w in state.words if set(w) <= set(letters))
    cert, sols = tables(len(letters), known)
    return cert, [state.words | {tuple(letters[i] for i in w) for w in s} for s in sols]

HALF = [(0,1,2),(0,1,3),(1,0,4),(1,0,5),(0,3,2),(0,4,2),(0,5,2),(0,4,3),(0,3,5),(4,0,5),(2,1,3),(1,2,4),(1,2,5),(1,3,4),(1,5,3),(1,5,4),
        (2,4,3),(2,3,5),(4,2,5),(3,5,4)]
STATES = []

def add(key, ws):
    s = State(key, ws); s.index = len(STATES); STATES.append(s); return s

def shape(t):
    return sorted(tuple(sorted((len(w), min(w.index(x), len(w) - 1 - w.index(x))) for w in t if x in w)) for x in LETTERS)

def like(s, t, parts):
    """Names p such that the words t are those of s with p[x] for x, and p keeps each part of the letters."""
    if len(s.words) != len(t) or shape(s.words) != shape(t): return None
    for ps in itertools.product(*(itertools.permutations(q) for q in parts)):
        p = [0] * 7
        for q, r in zip(parts, ps):
            for x, y in zip(q, r): p[x] = y
        for back in (False, True):
            if name(s.words, p, back) == t: return tuple(p), back
    return None

def child(t, parts, there, key):
    """The words t as a known or a new state, up to names that keep the parts."""
    for s in there:
        p = like(s, t, parts)
        if p: return (s.index, *p)
    s = add(key, t); there.append(s); return (s.index, tuple(LETTERS), False)

def complete(state, letters, parts, final, there, seen, guard=7):
    """All tables on the letters, if need be with tables on four of them first. `final` has the state for one of them. A way is for patterns
    in which the letter `guard` is a field of all lists."""
    cert, sols = facet(state, letters); best = None
    if len(cert) > 300:
        for z in itertools.combinations(letters[1:], 3):
            y = (0, *z)
            if {w for w in state.words if set(w) == set(y)}: continue
            c, ts = facet(state, y); total = len(c)
            for t in ts:
                total += len(facet(State("", t), letters)[0]) + 5
                if best and total >= best[0]: break
            else: best = (total, y, c, ts)
    if best and best[0] < 0.8 * len(cert):
        _, y, c, ts = best; kids = []
        for t in ts:
            n = len(there); k = child(t, parts, there, "part"); kids.append(k)
        state.ways.append((y, c, kids, guard))
        for k in kids:
            if k[0] not in seen: seen.add(k[0]); complete(STATES[k[0]], letters, parts, final, there, seen)
    else: state.ways.append((letters, cert, [final(t) for t in sols], guard))

pairs_state = add("pairs", ())
real = add("real", {tuple(x + 1 for x in w) for h in HALF for w in (h, h[::-1])})
ones, twos, threes = [], [], []
complete(real, (1, 2, 3, 4, 5, 6), None, lambda t: child(t, [(0,), (1, 2, 3, 4, 5, 6)], ones, "one"), [], set())
one, = ones

def moves(state, n, there, key):
    """The steps for one more common field c, if the first n are common ones. The new state has its common fields first."""
    done = set()
    for c in range(n, 7):
        if c in done: continue
        done |= {p[c] for p, _ in symmetries(state.words, n)}
        order = [*range(n), c, *(x for x in range(n, 7) if x != c)]  # the new letter i was order[i]
        place = {x: i for i, x in enumerate(order)}
        def final(t):
            i, p, back = child(name(t, [place[x] for x in LETTERS]), [tuple(range(n + 1)), tuple(range(n + 1, 7))], there, key)
            return i, tuple(order[x] for x in p), back
        parts = [tuple(range(n)), (c,), tuple(x for x in range(n, 7) if x != c)]
        complete(state, tuple(x for x in LETTERS if x != c), parts, final, [], set(), c)

moves(one, 1, twos, "two")
for s in list(twos): moves(s, 2, threes, "three")

# Ten arrangements of the words of three letters with letter 0, if each absent list has five fields or more.
arrs, finals = [], []
def arrange(state):
    left = [y for y in FOURS if not determined(state, y)]
    if not left: state.key = "arrangement"; finals.append(state); return
    y = min(left, key=lambda y: len(short(state, y))); cert, sols = facet(state, y); n = len(arrs)
    kids = [child(t, [(0,), (1, 2, 3, 4, 5, 6)], arrs, "part") for t in sorted({state.words | {w for w in t if len(w) < 4} for t in sols}, key=sorted)]
    state.ways.append((y, cert, kids, 8 if state is one else 7))
    for s in arrs[n:]: arrange(s)

def short(s, y): return {frozenset(w for w in t if len(w) < 4) for t in facet(s, y)[1]}
def determined(s, y): return any(t <= s.words for t in short(s, y)) and len(short(s, y)) == 1
FOURS = [(0, *z) for z in itertools.combinations(range(1, 7), 3)]
arrange(one)
print("arrangements", len(finals), "states", len(arrs), file=sys.stderr, flush=True)
for s in STATES: s.names = symmetries(s.words, {"one": 1, "two": 2, "three": 3}.get(s.key, 0)) if s.key not in ("part", "pairs", "real") else []
# --- the three separate pairs: the middle letters of the triples with one letter of each pair, up to names ---

PAIRS = [(1, 2), (3, 4), (5, 6)]
NAMES = []  # the names that keep the pairs
for o in itertools.permutations(range(3)):
    for f in itertools.product((0, 1), repeat=3):
        p = [0] * 7
        for i in range(3):
            for j in (0, 1): p[PAIRS[i][j]] = PAIRS[o[i]][j ^ f[i]]
        NAMES.append(tuple(p))
# Which triple comes next, for each state that isn't left to a search. The key has the triples with their middle letter in the middle.
SPLITS = {"": "135", "135": "236", "135 254": "145",
    "135 145 253": "136", "135 145 163 253": "236", "135 145 163 236 253": "245",
    "135 145 163 236 253 425": "246", "135 236": "146", "135 164 236": "246",
    "135 145 236 254": "146", "135 145 163 246 253": "236", "135 146 236": "245",
    "135 146 236 254": "145"}
SPLITS = {frozenset(k.split()): tuple(map(int, v)) for k, v in SPLITS.items()}

def split(state, there):
    y = next((y for k, y in SPLITS.items() if frozenset((*map(int, w),) for x in k for w in (x, x[::-1])) | SINGLES == state.words), None)
    if y is None: state.key = "split"; return
    letters = (0, *y); cert, sols = facet(state, y); kids = []; new = []
    for t in sols:
        for s in there:
            p = next((p for p in NAMES if name(s.words, p) == t), None)
            if p: kids.append((s.index, p, False)); break
        else:
            c = min(tuple(sorted(w for w in name(t, p) if len(w) > 1)) for p in NAMES)
            c = SINGLES | set(c); p = next(p for p in NAMES if name(c, p) == t); s = add("part", c); there.append(s); new.append(s); kids.append((s.index, p, False))
    state.ways.append((y, cert, kids, 7))
    for s in new: split(s, there)
split(STATES[0], [])
for s in STATES: s.names = s.names or [(tuple(LETTERS), False)]

# --- patterns ---

def lists(p, y):
    """The fields of the lists without the field y."""
    return tuple(sorted(tuple(x for x in LETTERS if p[x] >> i & 1) for i in range(3) if not p[y] >> i & 1))

def after(p, names): return tuple(p[x] for x in names)
def fits(p, y): return all(any(p[x] >> i & 1 for x in LETTERS if x not in y) for i in range(3))

def options(state, p):
    """The searches that could end the pattern: the field left out and the lists that are left, up to the names that keep the state."""
    out = set()
    for q, back in state.names:
        t = after(p, q)
        for y in LETTERS:
            ls = lists(t, y); l = tuple(map(len, ls))
            single = l == (5,) and state.key != "one"
            if single or l in ((2, 2), (3, 2), (2, 3), (3, 3), (4, 4), (3, 3, 3), (2, 2, 2)): out.add((state.index, y, ls))
    return frozenset(out)

WANTED = set()
def visit(state, p):
    if state.key in {1: ("one", "arrangement"), 2: ("two",), 3: ("three",)}.get(sum(m == 7 for m in p), ("split",)):
        o = options(state, p)
        if state.key == "split" : o = {x for x in o if x[1] == 0}
        if o: WANTED.add(frozenset(o)); return
    for y, _, kids, guard in state.ways:
        for names, _ in state.names or [(tuple(LETTERS), False)]:
            t = after(p, names)
            if (guard == 7 or (t[1:].count(7) == 0 if guard == 8 else t[guard] == 7)) and fits(t, y):
                for i, q, _ in kids: step(i, after(t, q))
                return
    raise ValueError((state.index, state.key, p))
@lru_cache(None)
def step(i, p): visit(STATES[i], p)

step(0, CLASSES[0])
for q in CLASSES[1:]:
    for t in set(itertools.permutations(q[1:])): step(2, (7, *t))

# --- the searches ---

ALL = sorted(set().union(*WANTED))
def line(o):
    i, y, ls = o; place = {x: j for j, x in enumerate(x for x in LETTERS if x != y)}; low = lambda w: NUMBER[6][tuple(place[x] for x in w)]
    return " ".join(str(n) for n in sorted(low(w) for w in STATES[i].words if y not in w)) + "|" + ";".join(
        " ".join(str(low(w)) for w in itertools.permutations(l)) for l in ls)

def search(options, *setting):
    """The shortest searches found: the numbers of the words that they use, and the certificates."""
    out = subprocess.run([SEARCH, "6", *map(str, setting)], input="\n".join(map(line, options)) + "\n", capture_output=True, text=True, check=True).stdout
    found = {}
    for l in out.splitlines():
        i, r = l.split(":", 1)
        if "|" in r: a, b = r.split("|"); found[options[int(i)]] = ([int(x) for x in a.split()], [int(x) for x in b.split()])
    return found

def choose(found, extra=60):
    """Few and short searches that end all patterns."""
    cost = {o: len(c) + extra for o, (_, c) in found.items()}
    wanted = [o & cost.keys() for o in WANTED]; assert all(wanted); left, pick = wanted, []
    while left:
        n = Counter(x for o in left for x in o); x = min(n, key=lambda x: (cost[x] / n[x], x)); pick.append(x); left = [o for o in left if x not in o]
    for x in sorted(pick, key=lambda x: (-cost[x], x)):
        rest = set(pick) - {x}
        if all(o & rest for o in wanted if x in o): pick.remove(x)
    return pick

def searches():
    first = search(ALL, 4000, 1, 4)
    pick = choose({**{o: ([], [0] * 9999) for o in ALL}, **first})
    return search(pick, 6000, 5, 4)

# --- the data ---

def number(w): return "".join(str(x + 1) for x in w)
def numbers(ws): return ", ".join(map(str, ws))
def packed(cert):
    """The numbers of a certificate for step REP72's `read 11`: 60 numbers of 11 bits at most in one, after a digit 1."""
    out = []
    for i in range(0, len(cert), 60):
        n = 1
        for x in cert[i:i + 60]: n = n << 11 | x
        out.append(hex(n))
    return ", ".join(out)
def wrap(text, indent="    "): return "\n".join(textwrap.wrap(text, 148, initial_indent=indent, subsequent_indent=indent, break_long_words=False))

def write(found):
    pick = sorted(choose(found)); core = STATES[2].words; order = {o: i for i, o in enumerate(pick)}
    out = [HEAD]
    out.append("/-- The words of the table for the six letters `1` to `6`, and the letter `0`. -/\nnoncomputable def core : List Nat := [\n" + wrap(numbers(sorted(map(int, map(number, core))))) + "]\n")
    tuple_ = lambda k: f"({k[0]}, [{numbers(k[1])}], {str(k[2]).lower()})"
    out.append("/-- The states: whether the words of `core` are known, and which others, the names that keep the words, the searches, and the steps. -/\n"
        "noncomputable def states : List (Bool × List Nat × List (List Nat × Bool) × List Nat × List Way) := [")
    rows = []
    for s in STATES:
        has = core <= s.words; ws = sorted(map(int, map(number, s.words - core if has else s.words)))
        names = sorted(s.names, key=lambda n: (n[0] != tuple(LETTERS) or n[1], n)) if s.names else [(tuple(LETTERS), False)]
        ways = [f"⟨{g}, [{numbers(y)}], [{packed(c)}], [{', '.join(map(tuple_, k))}]⟩" for y, c, k, g in s.ways]
        rows.append(f"  -- {s.index}\n" + wrap(f"({str(has).lower()}, [{numbers(ws)}], [{', '.join(f'([{numbers(n)}], {str(b).lower()})' for n, b in names)}], "
            f"[{numbers(order[o] for o in pick if o[0] == s.index)}], [{', '.join(ways)}])"))
    out.append(",\n".join(rows) + "]\n")
    out.append("/-- The searches: the letter left out, the fields of the lists without it, the numbers of the known words, and the certificate. -/\n"
        "noncomputable def lessons : List Lesson := [\n" + ",\n".join(wrap(f"⟨{y}, [{', '.join(f'[{numbers(l)}]' for l in ls)}], [{numbers(found[i, y, ls][0])}], "
        f"[{packed(found[i, y, ls][1])}]⟩", "  ") for i, y, ls in pick) + "]\n")
    out.append("end Cleap.Tests.REP185A")
    print("searches", len(pick), "steps", sum(len(found[o][1]) for o in pick), file=sys.stderr)
    print("\n".join(out))

HEAD = """import Cleap.Bridge.REP185AStates

/-!
# Cleap.Tests.REP185AData: the certificates of step REP185A

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md. Written by `scripts/rep185a/certificates.py`. Nothing relies on it: the
modules `Cleap/Tests/REP185A*.lean` check it. A word is written with one digit for each letter, one more than the
letter. A certificate is written for step REP72's `read 11`.
-/

namespace Cleap.Tests.REP185A

open Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare

set_option maxRecDepth 100000
"""

if __name__ == "__main__": write(searches())
