#!/usr/bin/env python3
"""Step M138: the tables of doc/reports/REPORT-M138.md, from the files that `measure.py` wrote.

    python3 scripts/m138/summary.py typed DIR | judge DIR | time DIR | places DIR

`DIR` may be `data`, which has the records of the report. `places` lists every place with the reason if it can't be asked.

It works out by itself what is right, and stops where Lean says something else."""

from __future__ import annotations

import json
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Sequence
from fractions import Fraction
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import measure as m  # noqa: E402

Row = tuple[tuple[int, ...], int]
"""`c · x + k ≤ 0`, with the innermost unknown first."""


# What is right, without Lean


def plan_exists(h: Sequence[int]) -> bool:
    """Ada does at least what Ben can't on a day, and Ben then does the rest. Between the least and the most, every sum of Ada's hours is possible."""
    need, ada_week, ben_week = h[:3]
    ada, ben = h[3:8], h[8:]
    if any(a + b < need for a, b in zip(ada, ben)):
        return False
    least, most = sum(max(0, need - b) for b in ben), sum(min(need, a) for a in ada)
    return least <= ada_week and 5 * need - min(most, ada_week) <= ben_week


def dot(cs: Sequence[int], xs: Sequence[int]) -> int:
    return sum(c * x for c, x in zip(cs, xs, strict=True))


def system(s: dict[str, Any]) -> list[Row]:
    return [(tuple(cs), k) for _, cs, k in s["rows"]]


def contradiction(rows: Sequence[Row], n: int, d: dict[str, Any]) -> bool:
    """Replays a derivation. Its last row must have no negative coefficient and a positive constant."""
    done: list[Row] = []

    def find(src: tuple[str, int]) -> Row | None:
        kind, i = src
        if kind == "unknown":
            return (tuple(-1 if j == i else 0 for j in range(n)), 0) if i < n else None
        among = rows if kind == "row" else done
        return among[i] if i < len(among) and len(among[i][0]) == n else None

    for (kind, a, *rest), cs, k in d["lines"]:
        got: Row | None
        if kind == "sum":
            parts = [(c, find(s)) for c, s in a]
            if any(c < 0 or r is None for c, r in parts):
                return False
            known = [(c, r) for c, r in parts if r is not None]
            got = tuple(sum(c * r[0][j] for c, r in known) for j in range(n)), sum(c * r[1] for c, r in known)
        else:
            of = find(rest[0])
            if a == 0 or of is None or any(c % a for c in of[0]):
                return False
            got = tuple(c // a for c in of[0]), ceil(Fraction(of[1], a))
        if got != (tuple(cs), k):
            return False
        done.append(got)
    last = find(d["last"])
    return last is not None and min(last[0], default=0) >= 0 and last[1] > 0


def valid(s: dict[str, Any], d: dict[str, Any], there: int | None) -> bool:
    """Whether `d` answers the request with the system `s`. `there` is the result of the query's term at the numbers of `d`, as Lean reads it."""
    rows, n = system(s), s["unknowns"]
    if d["answer"] == "yes":
        xs = d["us"][::-1]
        holds = len(xs) == n and all(dot(c, xs) + k <= 0 for c, k in rows)
        return holds and there == d["result"] and s["value"] in (None, there)
    return len(d["names"]) == n and system(d) == rows and [r[0] for r in d["rows"]] == [r[0] for r in s["rows"]] and d["value"] == s["value"] and contradiction(rows, n, d["derivation"])


def side(text: str, names: Sequence[str]) -> Row:
    """`2·x + y + 3`, read back."""
    cs, k = [0] * len(names), 0
    for part in text.split(" + "):
        c, _, x = part.rpartition("·")
        if x in names:
            cs[names.index(x)] += int(c or 1)
        else:
            k += int(part)
    return tuple(cs), k


def shown(text: str, names: Sequence[str]) -> list[tuple[int, Row]]:
    """The rows in a message with the number of their guard, 0 for the requested value."""
    out: list[tuple[int, Row]] = []
    for x in re.findall(r"^  (?:guard (\d+)|the requested value): (.*) ≤ (.*)$", text, re.M):
        (a, j), (b, k) = side(x[1], names), side(x[2], names)
        out.append((int(x[0] or 0), (tuple(p - q for p, q in zip(a, b)), j - k)))
    return out


def used(d: dict[str, Any]) -> list[int]:
    srcs = [s for (kind, a, *rest), _, _ in d["derivation"]["lines"] for s in ([x for _, x in a] if kind == "sum" else rest)]
    return sorted({i for kind, i in [*srcs, d["derivation"]["last"]] if kind == "row"})


# The tables


def said(find: dict[str, Any]) -> str:
    return str(find["direct"]["answer"] if "direct" in find else find["table"][0])


def reason(message: str) -> str:
    message = re.sub(r"\s+", " ", message)
    if "Unknown identifier" in message or "unknown identifier" in message.lower():
        return "a name of the theorem or definition around it"
    return message[:110]


def outcomes(name: str, rs: list[dict[str, Any]]) -> None:
    both = Counter((str(r["show"][0]), said(r["find"])) for r in rs)
    show, find = Counter(str(r["show"][0]) for r in rs), Counter(said(r["find"]) for r in rs)
    way = Counter("the search" if "direct" in r["find"] else r["find"]["why"].replace("Cleap.Bridge.NegFind.", "") for r in rs)
    print(f"\n{name}: {len(rs)}\n  show {dict(show.most_common())}; find {dict(find.most_common())}")
    print("  find by: " + ", ".join(f"{k} {n}" for k, n in way.most_common()))
    print("  another answer: " + (", ".join(f"{a} -> {b} {n}" for (a, b), n in both.most_common() if a != b) or "none"))
    for r in rs:
        a, b = r["show"][0], said(r["find"])
        assert a not in ("yes", "no") or a == b, f"lost or contradicted: {r}"


def typed(out: Path) -> None:
    rs = m.load(out / "typed.jsonl")
    by = {r["key"]: r for r in rs}
    ps = m.places(m.M33)
    texts = m.distinct(ps)
    of = {(m.written(p), p.scope): m.request(p).key for p in texts.values()}
    everywhere = [by[of[m.written(p), p.scope]] for p in ps if p.request is not None]
    print(f"{len(ps)} places, {len(everywhere)} with a request, {len(texts)} different texts")
    asked = {n: [r for r in rs if r["set"] == n and "query" in r] for n in ("places", "later")}
    for n in ("places", "later"):
        out_ = [r for r in rs if r["set"] == n and "left out" in r]
        print(f"\n{n}: {sum(r['set'] == n for r in rs)} texts, {len(out_)} that Lean can't ask")
        for r in rs:
            if r["set"] == n and "not read" in r:
                print(f"  not read: {r['key']}: {r['not read'][:90]!r}")
        for why, k in Counter(reason(r["left out"]) for r in out_).most_common():
            print(f"  {k:3d} {why}")
    outcomes("The places in the text", [r for r in everywhere if "query" in r])
    outcomes("Different texts, as step LU2 counts", asked["places"])
    one = m.unique(out, "places")
    outcomes("Different requests", one)
    print(f"  without what a request brings or lists, as step M33 counts: {len({json.dumps([r['query'], r['inputs'], r['value']]) for r in one})}")
    fresh = {m.identity(r) for r in m.unique(out, "later")} - {m.identity(r) for r in one}
    outcomes("Different requests of later files, without these", [r for r in m.unique(out, "later") if m.identity(r) in fresh])
    for n in ("weeks", "held", "held weeks", "plans"):
        outcomes(n, [r for r in rs if r["set"] == n and "query" in r])
    right = {r.key: x for r, x in m.held()}
    for n in ("weeks", "held weeks", "held"):
        wrong = [r["key"] for r in rs if r["set"] == n and said(r["find"]) not in ("open", "limit") and said(r["find"]) != ("yes" if (right[r["key"]] if n == "held" else plan_exists([int(x) for x in r["inputs"]])) else "no")]
        assert not wrong, wrong
    evidence = [r for r in rs if "query" in r and "direct" in r["find"]]
    for r in evidence:
        d = r["find"]["direct"]
        assert valid(r["system"], d, d.get("result")), r
        if d["answer"] == "no":
            rows = [(d["rows"][i][0], (tuple(d["rows"][i][1]), d["rows"][i][2])) for i in used(d)]
            assert shown(r["find"]["text"], d["names"]) == rows, r
    print(f"\nEvidence that holds, worked out again: {len(evidence)}, {sum(r['find']['direct']['answer'] == 'no' for r in evidence)} of them derivations whose rows were read back from the message")


def places(out: Path) -> None:
    by = {r["key"]: r for r in m.load(out / "typed.jsonl")}
    ps = m.places(m.M33)
    of = {(m.written(p), p.scope): m.request(p).key for p in m.distinct(ps).values()}
    first: dict[str, str] = {}
    print("file\tline\tquery\tasked\trequest\twhat it is\tthe same request as")
    for p in ps:
        what, same = p.why or "", ""
        if p.request is not None:
            r = by[of[m.written(p), p.scope]]
            what = "can't be asked: " + re.sub(r"\s+", " ", r["left out"]) if "left out" in r else "asked"
            if "query" in r:
                here = f"{p.file}:{p.line}"
                same = first.setdefault(m.identity(r), here)
                same = "" if same == here else same
        print("\t".join([p.file, str(p.line), p.query, "any" if p.any else "value", p.request or "", what, same]))


def judge(out: Path) -> None:
    subjects = {(s["key"], s["i"]): s for s in m.load(out / "subjects.jsonl")}
    counts: dict[str, Counter[tuple[bool, str]]] = defaultdict(Counter)
    for j in m.load(out / "judged.jsonl"):
        s, d = subjects[j["key"], j["i"]], j["evidence"]
        right = valid(s, d, j["result there"])
        what = f"{d['answer']}, " + ("another request" if j["what"].startswith("from ") else j["what"])
        counts[what][right, j["verdict"]] += 1
        assert j["verdict"] == ("accepted" if right else "refused"), (s["request"], j)
    print(f"{len(subjects)} requests; valid and accepted, invalid and refused:")
    for what, c in counts.items():
        print(f"  {what:32s}{c[True, 'accepted']:5d}{c[False, 'refused']:5d}")
    print(f"  {'together':32s}{sum(c[True, 'accepted'] for c in counts.values()):5d}{sum(c[False, 'refused'] for c in counts.values()):5d}")
    n = 0
    for s in subjects.values():
        for text, names in ((s["text"], s["names"]), (s["plain"], s["numbered"])):
            for guard, row in shown(text, names):
                assert (guard, row) in [(g, (tuple(cs), k)) for g, cs, k in s["rows"]], (s["request"], text)
                n += 1
        assert s["plain"].count("\n") == s["text"].count("\n")
        assert [r for _, r in shown(s["text"], s["names"])] == [r for _, r in shown(s["plain"], s["numbered"])]
    print(f"{n} rows read back from messages, half of them with numbered unknowns")


def spread(xs: list[float]) -> str:
    s = sorted(xs)
    return f"median {statistics.median(s):6.0f}  95% {s[int(0.95 * (len(s) - 1))]:6.0f}  most {s[-1]:6.0f}  sum {sum(s) / 1000:6.1f} s"


def verdict(text: str, error: bool) -> str:
    if error:
        return "limit" if re.search("heartbeats|recursion depth|timeout", text) else "error"
    text = text.split(":\n", 1)[1] if text.startswith("asked the query's table") else text
    return "yes" if text.startswith("has a result") else "open" if text.startswith(("unanswered", "unattainable")) else "no"


def time(out: Path) -> None:
    sets: dict[str, dict[str, dict[str, list[dict[str, Any]]]]] = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    for path in sorted(out.glob("time-*.jsonl")) or [out / "time.jsonl"]:
        for r in m.load(path):
            sets[r["set"]][r["request"]][r["way"]].append(r)
    weight: Counter[str] = Counter()
    key_of = {m.identity(r): r["key"] for r in m.unique(out, "places")}
    for r in m.load(out / "typed.jsonl"):
        if r["set"] == "places" and "query" in r:
            weight[key_of[m.identity(r)]] += 1
    for name, asked in sets.items():
        ways = [w for w in m.WAYS if any(w in r for r in asked.values())]
        ms = {k: {w: statistics.median(x["us"] for x in r[w]) / 1000 for w in ways} for k, r in asked.items()}
        print(f"\n{name}: {len(asked)} requests, {max(len(x) for r in asked.values() for x in r.values())} repeats")
        for w in ways:
            texts = [{(x["text"], x["error"]) for x in r[w]} for r in asked.values()]
            changing = sum(len(t) > 1 for t in texts)
            v = Counter(verdict(*sorted(t)[0]) for t in texts)
            beats = [statistics.median(x["beats"] for x in r[w]) for r in asked.values()]
            print(f"  {w:10s} yes {v['yes']:3d} no {v['no']:3d} open {v['open']:3d} limit {v['limit']:3d} error {v['error']}; ms {spread([x[w] for x in ms.values()])}; heartbeats median {statistics.median(beats):.0f}, sum {sum(beats) / 1e6:.1f} M"
                  + (f"; {changing} texts change" if changing else ""))
        if name == "places":
            print("  each as often as it stands in the files: " + "; ".join(f"{w} {sum(ms[k][w] * weight[k] for k in ms) / 1000:.1f} s, {spread([ms[k][w] for k in ms for _ in range(weight[k])])}" for w in m.ORDERS))
        for w, base in (("find", "show"), ("capped", "show"), ("show again", "show"), ("find again", "find")):
            if w in ways and base in ways:
                d = {k: x[w] - x[base] for k, x in ms.items()}
                print(f"  {w} against {base}: {sum(x < -100 for x in d.values())} faster and {sum(x > 100 for x in d.values())} slower by more than 100 ms; median {statistics.median(d.values()):+.0f}, least {min(d.values()):+.0f}, most {max(d.values()):+.0f}")
                for k, x in sorted(d.items(), key=lambda kx: -kx[1]) if w == "find" or w == "capped" else ():
                    if x > 100:
                        more = statistics.median(r["beats"] for r in asked[k][w]) / statistics.median(r["beats"] for r in asked[k][base])
                        print(f"    {x:+6.0f} on {ms[k][base]:6.0f}, heartbeats times {more:.2f}  {k}" + (f"  (show again {ms[k]['show again'] - ms[k]['show']:+.0f})" if "show again" in ways else ""))


def main(args: list[str]) -> None:
    match args:
        case ["typed" | "judge" | "time" | "places" as what, directory]:
            {"typed": typed, "judge": judge, "time": time, "places": places}[what](Path(directory).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
