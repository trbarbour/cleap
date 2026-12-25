#!/usr/bin/env python3
"""Step M33: checks the runs of `m33` without Lean, and prints the tables of doc/reports/REPORT-M33.md.

    summary.py DIR

The generated requests are those of `cases.py`, made again here. Each sum, each derivation (by `scripts/m26/join.py`) and each point is worked out on them. The
decision at the end follows the rule of PROTOCOL.md."""
import ast
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import NamedTuple

from cases import FILES, FRESH, HERE, Request, files

sys.path.insert(0, str(HERE.parent / "m26"))
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

SETS = ("client", *FILES)
WAYS = ("table", "elim", "bound", "elim-bound", "bound-elim")
DECIDE = ("client", *FRESH)


class Reply(NamedTuple):
    answer: str  # no, yes, open
    kind: str  # of the evidence, or the reasons
    evidence: str


class Case(NamedTuple):
    key: str
    inside: bool
    same_rows: bool
    work_elim: str
    work_bound: str
    replies: dict[str, Reply]


def read(path: Path) -> list[Case]:
    out = []
    for line in path.open():
        key, _, _, grammar, rows, _, work_e, work_b, *rest = line.rstrip("\n").split("\t")
        assert len(rest) == 3 * len(WAYS), line
        replies = {w: Reply(*rest[3 * i:3 * i + 3]) for i, w in enumerate(WAYS)}
        out.append(Case(key, grammar == "in", rows == "same", work_e, work_b, replies))
    return out


def summed(r: Request, ls: list[int], value: bool) -> bool:
    """A sum of guards has one multiplier for each guard, negative only for an equation. With the value's equation it has one for each row."""
    rows = r.rows() if value else [(g.coeffs, g.const) for g in r.guards]
    free = [False] * len(rows) if value else [g.equation for g in r.guards]
    return (len(ls) == len(rows) and all(m >= 0 or f for m, f in zip(ls, free, strict=True))
            and all(sum(m * cs[j] for m, (cs, _) in zip(ls, rows, strict=True)) >= 0 for j in range(r.unknowns))
            and sum(m * k for m, (_, k) in zip(ls, rows, strict=True)) > 0)


def holds(r: Request, reply: Reply) -> bool:
    match reply.kind:
        case "guards":
            return summed(r, ast.literal_eval(reply.evidence), False)
        case "equation":
            return r.value is not None and summed(r, ast.literal_eval(reply.evidence), True)
        case "derivation" | "rounded":
            return bool(derived((r.unknowns, r.rows()), reply.evidence))
        case "point":
            y = ast.literal_eval(reply.evidence)[::-1]
            return len(y) == r.unknowns and min(y) >= 0 and all(g.holds(y) for g in r.guards) and r.value in (None, y[0])
    return True  # of today's command: its type says it, and there is no evidence in the text


def spread(xs: list[float], unit: float = 1) -> str:
    if not xs:
        return "none"
    s = sorted(xs)
    return " / ".join(f"{x / unit:.3g}" for x in (s[len(s) // 2], s[len(s) * 99 // 100], s[-1]))


def median(xs: list[float]) -> float:
    return sorted(xs)[len(xs) // 2]


def answers(name: str, cases: list[Case]) -> None:
    print(f"\n== {name}: {len(cases)} requests, {sum(c.inside for c in cases)} inside the grammar; other rows: {[c.key for c in cases if not c.same_rows]}")
    for w in WAYS[:3]:
        for a in ("no", "yes", "open"):
            kinds = Counter(c.replies[w].kind for c in cases if c.replies[w].answer == a)
            if kinds:
                print(f"  {w:6} {a:4} {sum(kinds.values()):5}  {', '.join(f'{k}: {n}' for k, n in kinds.most_common())}")
    table = Counter(tuple(c.replies[w].answer for w in WAYS[:3]) for c in cases)
    print("  (table, elim, bound):", "; ".join(f"{'/'.join(k)}: {n}" for k, n in table.most_common()))
    for w, others in (("elim", ["bound"]), ("bound", ["elim"]), ("table", ["elim", "bound"])):
        alone = [c for c in cases if c.replies[w].answer != "open" and all(c.replies[o].answer == "open" for o in others)]
        print(f"  {w} answers and {' and '.join(others)} not: {len(alone)}")
    left = [c for c in cases if c.replies["table"].answer == "open"]
    found = {w: sum(c.replies[w].answer != "open" for c in left) for w in WAYS[1:]}
    print(f"  today's command has no answer: {len(left)}, inside the grammar {sum(c.inside for c in left)}; of these answered by {found}")
    combos = [sum(int(part.split("/")[0]) for part in c.work_elim.split("+")) for c in cases]
    print("  combinations, median / 99% / most:", spread([float(x) for x in combos]))
    for i, what in enumerate(("rounds", "simplex steps", "facts")):
        print(f"  {what}:", spread([float(c.work_bound.split("/")[i]) for c in cases]))


class Costs(NamedTuple):
    first: dict[str, float]
    usual: dict[str, float]  # nanoseconds, the median of the repeats


def times(path: Path) -> dict[str, Costs]:
    out = {}
    for line in path.open():
        key, *ways = line.rstrip("\n").split("\t")
        runs = [[float(x) for x in w.split()] for w in ways]
        out[key] = Costs({w: r[0] for w, r in zip(WAYS, runs, strict=True)}, {w: median(r[1:]) for w, r in zip(WAYS, runs, strict=True)})
    return out


def kernel(path: Path) -> dict[tuple[str, str], tuple[str, float]]:
    out = {}
    for line in path.open():
        key, way, theorem, micros = line.rstrip("\n").split("\t")
        assert (key, way) not in out, key
        out[key, way] = theorem, float(micros)
    return out


def settled(c: Case, way: str) -> str | None:
    """The finder whose evidence an order returns."""
    return next((w for w in way.split("-") if c.replies[w].answer != "open"), None)


def timing(name: str, cases: list[Case], cost: dict[str, Costs], checks: dict[tuple[str, str], tuple[str, float]]) -> dict[str, list[float]]:
    print(f"\n== {name}, compiled search, microseconds, median / 99% / most over the requests")
    for w in WAYS:
        print(f"  {w:10} {spread([cost[c.key].usual[w] for c in cases], 1000):28} first run {spread([cost[c.key].first[w] for c in cases], 1000)}")
    for w, other in (("elim", "elim-bound"), ("bound", "bound-elim")):
        some = [c for c in cases if c.replies[w].answer == "open"]
        print(f"  where {w} has no answer ({len(some)}): {other} {spread([cost[c.key].usual[other] for c in some], 1000)}")
    by: dict[tuple[str, str], list[float]] = defaultdict(list)
    for (_, way), (theorem, t) in checks.items():
        by[way, theorem].append(t)
    print("  kernel's check of the evidence, milliseconds:", "; ".join(f"{w} {t} ({len(xs)}) {spread(xs, 1000)}" for (w, t), xs in sorted(by.items())))
    both = [c.key for c in cases if (c.key, "elim") in checks and (c.key, "bound") in checks]
    if both:
        print(f"  the {len(both)} that both answer: elim {spread([checks[k, 'elim'][1] for k in both], 1000)}, bound {spread([checks[k, 'bound'][1] for k in both], 1000)}")
    total = {}
    for w in WAYS[3:]:
        total[w] = [cost[c.key].usual[w] / 1000 + (checks[c.key, s][1] if (s := settled(c, w)) else 0) for c in cases]
        print(f"  search and check, {w}: {spread(total[w], 1000)} ms")
    return total


def permuted(cases: list[Case], originals: dict[str, Case]) -> None:
    print("\n== permuted: requests whose answer (no, yes or none) changes")
    for w in WAYS[:3]:
        changed: Counter[str] = Counter()
        for c in cases:
            name, tag = c.key.split("()")[0].rsplit("-", 1)
            before = originals[f"{name}() any"].replies[w].answer
            if before != c.replies[w].answer:
                changed[f"{tag} {before} to {c.replies[w].answer}"] += 1
        print(f"  {w}: {sum(changed.values())} {dict(sorted(changed.items()))}")


def cold(rows: list[list[str]]) -> None:
    bases: dict[tuple[str, str, str], tuple[float, float, float]] = {}
    for s, key, i, mode, _, _, _, _, seconds, kb, size in rows:
        if mode == "none":
            bases[s, key, i] = float(seconds), float(kb), float(size)
    print("\n== whole commands in a new process, median / 99% / most; beyond the same process with the request alone")
    kinds: dict[tuple[str, str, str], list[tuple[float, ...]]] = defaultdict(list)
    over: Counter[tuple[str, str]] = Counter()
    for s, key, i, mode, way, what, search, check, seconds, kb, size in rows:
        if what == "over":
            over[mode, way] += 1
            continue
        b = bases[s, key, i]
        kinds[mode, way, what].append((float(seconds) - b[0], float(kb) - b[1], float(size) - b[2], float(search), float(check), float(seconds)))
    for (mode, way, what), xs in sorted(kinds.items()):
        c = list(zip(*xs))
        print(f"  {mode:8} {way:10} {what:13} {len(xs):4} runs; seconds {spread(list(c[0]))}; MB {spread(list(c[1]), 1024)}; bytes {spread(list(c[2]))}; "
              f"search ms {spread(list(c[3]), 1000)}; kernel ms {spread(list(c[4]), 1000)}")
    print("  over 60 seconds:", dict(over))
    print("  the process alone, seconds:", {client: spread([b[0] for k, b in bases.items() if (k[0] == "client") is client]) for client in (True, False)}, "client or not")
    for way in WAYS:
        if some := [float(r[8]) if r[5] != "over" else 60 for r in rows if r[3] == "evidence" and r[4] == way]:
            print(f"  {way:10} whole process, all {len(some)} runs: {spread(some)} s")


def shown(path: Path, table: Path) -> None:
    """The command itself, beside the way `table` on the same requests: medians of three runs, seconds beyond the empty process."""
    runs: dict[tuple[str, str, str], list[tuple[float, float]]] = defaultdict(list)
    for line in path.open():
        key, _, mode, seconds, kb, said = line.rstrip("\n").split("\t")
        assert said != "over", key
        runs["command", mode, key].append((float(seconds), float(kb)))
    keys = sorted({k for _, _, k in runs})
    status = {}
    for line in table.open():
        s, key, _, mode, _, what, _, _, seconds, kb, _ = line.rstrip("\n").split("\t")
        if s == "client":
            runs["table", "none" if mode == "none" else "show", key].append((float(seconds), float(kb)))
            if mode != "none":
                status[key] = what
    print("\n== `#logic_neg_show` on the client requests of the sample")
    more: dict[tuple[str, str, int], list[float]] = defaultdict(list)
    for key in keys:
        for way in ("command", "table"):
            for i in (0, 1):
                more[way, status[key], i].append(median([r[i] for r in runs[way, "show", key]]) - median([r[i] for r in runs[way, "none", key]]))
    for (way, what, i), xs in sorted(more.items()):
        print(f"  {way:8} {what:12} ({len(xs)}) {'MB' if i else 'seconds'}: {spread(xs, 1024 if i else 1)}")
    whole = [median([r[0] for r in runs["command", "show", key]]) for key in keys]
    print("  the whole process, seconds:", spread(whole))


def decide(cases: dict[str, list[Case]], total: dict[str, dict[str, list[float]]]) -> None:
    print("\n== the rule of PROTOCOL.md")
    left = [c for s in DECIDE for c in cases[s] if c.replies["table"].answer == "open" and c.replies["bound-elim"].answer != "open"]
    print(f"  2. answered by the finders and not by today's command: {len(left)}")
    wins: Counter[str] = Counter()
    for s in DECIDE:
        for name, percent in (("median", 50), ("99%", 99)):
            a, b = (sorted(total[s][w])[len(total[s][w]) * percent // 100] for w in WAYS[3:])
            better = "elim-bound" if a <= 0.8 * b else "bound-elim" if b <= 0.8 * a else "neither"
            wins[better] += 1
            print(f"  3. {s} {name}: elim-bound {a / 1000:.3g} ms, bound-elim {b / 1000:.3g} ms: {better}")
    print("    ", dict(wins))
    print("  4. alone answered:", {w: sum(c.replies[w].answer != "open" for s in DECIDE for c in cases[s]) for w in ("elim", "bound")})
    print("  5. client requests inside the grammar without an answer today:", sum(c.inside and c.replies["table"].answer == "open" for c in cases["client"]))


def main() -> None:
    out = Path(sys.argv[1])
    cases = {s: read(out / f"{s}.replies") for s in SETS}
    checked = 0
    for name, requests in files().items():
        for r, c in zip(requests, cases[name], strict=True):
            assert r.key() == c.key
            for w, reply in c.replies.items():
                assert holds(r, reply), (c.key, w, reply)
                checked += reply.evidence != "-"
    print(f"{checked} pieces of evidence hold, worked out without Lean")
    assert all(c.replies[w].answer == "yes" or c.replies[w].answer == "open" for c in cases["neighbours"] for w in WAYS)
    for s in SETS:
        answers(s, cases[s])
    permuted(cases["permuted"], {c.key: c for s in FRESH for c in cases[s]})
    total = {s: timing(s, cases[s], times(out / f"{s}.times"), kernel(out / f"{s}.kernel")) for s in SETS}
    print("\n== a whole set in one process: answers, seconds, kilobytes")
    print((out / "memory.tsv").read_text().rstrip())
    for name in ("cold.tsv", "cold-table.tsv"):
        cold([line.rstrip("\n").split("\t") for line in (out / name).open()])
    shown(out / "show.tsv", out / "cold-table.tsv")
    decide(cases, total)


if __name__ == "__main__":
    main()
