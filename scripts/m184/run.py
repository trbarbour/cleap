#!/usr/bin/env python3
"""Step M184: how much a table's evidence excludes, as it is said on request. PROTOCOL.md describes the rules.

    python3 scripts/m184/run.py ask DIR           # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m184/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m184/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M184Explain` and the other clients in the project, and `lake build` here.
"""

from __future__ import annotations

import importlib.util
import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "m177"
JOBS = os.cpu_count() or 1
SEED = 184
HEAD = "import Said\nopen Cleap.Bridge.NegTable\n"
FAR = 40
"""How far the search without Lean goes for an unknown that the guards don't bound."""
TRIES = 300
SHOWN = 8


def load() -> Any:
    """Step M177's program, for its requests and its search."""
    spec = importlib.util.spec_from_file_location("m177_run", OLD / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m177_run"] = module
    spec.loader.exec_module(module)
    return module


M177 = load()

Numbers = dict[str, int]


@dataclass(frozen=True)
class Case:
    ranges: tuple[tuple[str, int, int | None], ...]
    scope: str
    guards: tuple[int, ...]

    def has(self, v: Numbers) -> bool:
        return all(lo <= v[x] and (hi is None or v[x] <= hi) for x, lo, hi in self.ranges)


@dataclass(frozen=True)
class Said:
    """An explanation, read back from its text. Places are counted from 0."""

    scope: str
    value: int | None
    guards: tuple[tuple[int, str], ...]
    cases: tuple[Case, ...]
    more: int


SCOPES = (
    (r"there is no result at all", "every"),
    (r"no result is (\d+) or less", "upTo"),
    (r"no result is (\d+) or more", "from"),
    (r"(\d+) is no result\. This evidence says nothing about any other number", "only"),
)
CASES = ((r"no result", "every"), (r"none is (\d+) or less", "upTo"), (r"none is (\d+) or more", "from"))


def scope_of(text: str, forms: tuple[tuple[str, str], ...]) -> tuple[str, int | None]:
    for form, name in forms:
        if m := re.fullmatch(form, text):
            return name, int(m[1]) if m.groups() else None
    raise ValueError(f"no scope: {text}")


def places(text: str) -> tuple[int, ...]:
    assert re.fullmatch(r"guard \d+|guards \d+(, \d+)* and \d+", text), text
    return tuple(int(x) - 1 for x in re.findall(r"\d+", text))


def range_of(text: str) -> tuple[str, int, int | None]:
    if m := re.fullmatch(r"(\w+) ≥ (\d+)", text):
        return m[1], int(m[2]), None
    if m := re.fullmatch(r"(\w+) ≤ (\d+)", text):
        return m[1], 0, int(m[2])
    if m := re.fullmatch(r"(\w+) = (\d+)", text):
        return m[1], int(m[2]), int(m[2])
    m = re.fullmatch(r"(\d+) ≤ (\w+) ≤ (\d+)", text)
    assert m, text
    return m[2], int(m[1]), int(m[3])


def read(text: str) -> Said:
    """Every line has to be understood."""
    lines = text.split("\n")
    head = lines.pop(0)
    assert head.startswith("how much is excluded: ")
    scope, value = scope_of(head.removeprefix("how much is excluded: "), SCOPES)
    assert lines.pop() == "checked by the kernel on the query itself"
    named: tuple[int, ...] = ()
    guards: list[tuple[int, str]] = []
    if lines and lines[0].startswith("by guard"):
        named = places(lines.pop(0).removeprefix("by ").removesuffix(" alone:"))
        while lines and (m := re.fullmatch(r"  guard (\d+): (.*)", lines[0])):
            guards.append((int(m[1]) - 1, m[2]))
            lines.pop(0)
        assert tuple(i for i, _ in guards) == named
    cases: list[Case] = []
    count, more = 1, 0
    if lines:
        m = re.fullmatch(r"in (\d+) cases:", lines.pop(0))
        assert m
        count = int(m[1])
        while lines and (m := re.fullmatch(r"  if (.*?): (.*?)(?:, by (guards? .*))?", lines[0])):
            s, w = scope_of(m[2], CASES)
            assert w is None or w == value or value is None
            value = w if value is None else value
            cases.append(Case(tuple(range_of(x) for x in m[1].split(" and ")), s, places(m[3]) if m[3] else ()))
            lines.pop(0)
        if lines and (m := re.fullmatch(r"  and (\d+) more cases", lines[0])):
            more = int(m[1])
            lines.pop(0)
        assert len(cases) + more == count and (len(cases) == SHOWN or not more)
    assert not lines, lines
    return Said(scope, value, tuple(guards), tuple(cases), more)


def python(text: str) -> str:
    """A printed row as a Python expression."""
    return str(M177.linear(text.replace("·", " * ")))


def excludes(scope: str, value: int | None, r: int) -> bool:
    if scope == "every":
        return True
    assert value is not None
    return r <= value if scope == "upTo" else r >= value if scope == "from" else r == value


def farther(q: Any, inputs: tuple[int, ...], shown: tuple[int, ...]) -> set[int]:
    """The results with unknowns up to `FAR` where the guards at these places don't bound them, or up to 12 where there are more than three of those."""
    known = M177.ranges(q, inputs, [q.guards[i] for i in shown])
    if known is None:
        return set()
    open_ = sum(hi is None for _, hi in known.values())
    few = FAR if open_ <= 3 else 12
    names = list(q.private)
    # An unknown that no shown guard mentions, and that isn't in the result, needs only one number.
    used = set(re.findall(r"[a-z]\w*", " ".join([q.result, *(q.guards[i] for i in shown)])))
    span = {x: range(lo, (lo if x not in used else lo + few if hi is None else hi) + 1) for x, (lo, hi) in known.items()}
    v: Numbers = dict(zip(q.public, inputs, strict=True))
    checks = [[compile(q.guards[i], "guard", "eval") for i in shown if max((names.index(x) for x in re.findall(r"[a-z]\w*", q.guards[i]) if x in names), default=0) == k] for k in range(len(names))]
    result = compile(q.result, "result", "eval")
    found: set[int] = set()

    def go(k: int) -> None:
        if k == len(names):
            found.add(eval(result, {}, v))
            return
        for n in span[names[k]]:
            v[names[k]] = n
            if all(eval(c, {}, v) for c in checks[k]):
                go(k + 1)

    go(0)
    return found


def judge(a: Any, s: Said, further: bool) -> list[str]:
    """What is wrong with an explanation as a person reads it."""
    q = a.query
    out: list[str] = []
    if a.value is not None and s.value is not None and s.value != a.value:
        out.append(f"about {s.value}, not {a.value}")
    if any(not 0 <= i < len(q.guards) for i, _ in s.guards):
        return [*out, "a guard that isn't there"]
    shown = tuple(i for i, _ in s.guards)
    for keep in (None, shown):
        if bad := sorted(r for r in M177.results(q, a.inputs, keep).results if excludes(s.scope, s.value, r)):
            out.append(f"{s.scope} by {keep}, but {bad[:3]} are results")
    if further and (bad := sorted(r for r in farther(q, a.inputs, shown) if excludes(s.scope, s.value, r))):
        out.append(f"{s.scope}, but {bad[:3]} are results farther away")
    rng = random.Random(f"{SEED} {a.key}")
    public = dict(zip(q.public, a.inputs, strict=True))
    top = max([4, *(n + 2 for c in s.cases for _, lo, hi in c.ranges for n in (lo, hi or 0))])
    faults: set[str] = set()
    for _ in range(TRIES):
        v = public | {x: rng.randint(0, top) for x in q.private}
        for i, text in s.guards:
            if bool(eval(python(text), {}, v)) != bool(eval(q.guards[i], {}, v)):
                faults.add(f"guard {i + 1} isn't {text}")
        inside = [c for c in s.cases if c.has(v)]
        if s.cases and (len(inside) > 1 or not inside and not s.more):
            faults.add(f"{len(inside)} cases for {v}")
        for c in inside:
            if all(eval(q.guards[i], {}, v) for i in c.guards) and excludes(c.scope, s.value, eval(q.result, {}, v)):
                faults.add(f"a case that isn't so: {c}")
    return out + sorted(faults)[:3]


def spoiled(s: Said) -> list[tuple[str, Said]]:
    """Wrong explanations made from a right one."""
    out: list[tuple[str, Said]] = []
    if s.scope in ("upTo", "from"):
        out.append(("the other side", replace(s, scope="from" if s.scope == "upTo" else "upTo")))
    if s.scope == "only":
        out += [("one side of a value alone", replace(s, scope=x)) for x in ("upTo", "from")]
    if len(s.guards) > 1:
        i, j = s.guards[0], s.guards[1]
        out.append(("two guards exchanged", replace(s, guards=((i[0], j[1]), (j[0], i[1]), *s.guards[2:]))))
    if s.cases:
        c = s.cases[0]
        x, lo, hi = c.ranges[0]
        out.append(("a number changed in a case", replace(s, cases=(replace(c, ranges=((x, lo + (hi is None), None if hi is None else hi + 1), *c.ranges[1:])), *s.cases[1:]))))
    return out


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    # What was said is kept in a file, so that a run that stops can be looked at.
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.out").write_text(r.stdout)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Any]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M184\t") for r in [json.loads(x.removeprefix("M184\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {len(missing)} requests, first {missing[:3]}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} requests")


def ask(out: Path) -> None:
    chosen = list(enumerate(M177.asks()))
    files = {f"ask{part}": HEAD + "".join(f'm184_ask "{i}" {a.lean()}\n' for i, a in chosen[part::JOBS]) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def before(name: str) -> list[dict[str, Any]]:
    return [json.loads(x) for x in (OLD / name).read_text().splitlines()]


def time(out: Path) -> None:
    every = M177.asks()
    old = {r["index"] for r in before("times.jsonl")}
    others = [r["index"] for r in before("runs.jsonl") if r["form"] != "no evidence" and r["index"] not in old][::40]
    chosen = [(i, every[i]) for i in [*sorted(old), *others]]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(f'm184_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


def tables(path: Path, times: Path | None) -> None:
    every = M177.asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    old = {r["index"]: r for r in before("runs.jsonl")}
    wrong: list[str] = []
    reasons: dict[str, Counter[str]] = {}
    kinds: dict[tuple[str, str], set[str]] = {}
    against: Counter[tuple[str, str]] = Counter()
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    full, short, longest, unbounded = [], [], 0, 0
    fewer = 0
    for r in rows:
        a, was = every[r["index"]], old[r["index"]]
        assert a.key == r["key"] == was["key"]
        if not r["same"] or not r["begins"]:
            wrong.append(f"{a.key}: the reply is changed")
        if r["short"] is None:
            m = re.fullmatch(r"how much is excluded isn't said(?: \((.*)\))?: (.*)", r["said"])
            if m is None or was["scope"] or r["form"] != was["form"] or (m[1] or "no evidence") != r["form"]:
                wrong.append(f"{a.key}: {r['said']}, but recorded {was}")
                continue
            reasons.setdefault(m[2], Counter())[r["form"]] += 1
            kinds.setdefault((r["form"], m[2]), set()).add(was["why"])
            continue
        f, s = r["full"], r["short"]
        if not (f["accepted"] and s["accepted"]):
            wrong.append(f"{a.key}: the kernel refuses a tree")
        if (s["scope"], s["shown"], s["leaves"]) != (was["scope"], was["shown"], was["leaves"]):
            wrong.append(f"{a.key}: {s}, but recorded {was}")
        against[f["scope"], s["scope"]] += 1
        fewer += set(s["shown"]) < set(f["shown"])
        if not set(s["shown"]) <= set(f["shown"]):
            wrong.append(f"{a.key}: the short tree has a guard that the full one hasn't")
        if any(excludes(f["scope"], 5, n) and not excludes(s["scope"], 5, n) for n in range(11)):
            wrong.append(f"{a.key}: the short tree excludes less")
        full.append(f["leaves"])
        short.append(s["leaves"])
        said = read(r["said"])
        longest = max(longest, r["said"].count("\n") + 1)
        if (said.scope, [i for i, _ in said.guards]) != (s["scope"], s["shown"]):
            wrong.append(f"{a.key}: the text says {said}")
        # An explanation of one or two cases may leave the value unsaid. Then it is the one asked for.
        said = replace(said, value=a.value if said.value is None else said.value)
        further = not M177.results(a.query, a.inputs, None).complete
        unbounded += further
        wrong += [f"{a.key}: {x}" for x in judge(a, said, further)]
        for what, x in spoiled(said):
            made[what] += 1
            seen[what] += bool(judge(a, x, False))
    print(f"{len(rows)} requests, {len(full)} explained; replies as before: {sum(r['same'] and r['begins'] for r in rows)}\n")
    print("not explained")
    for text, forms in sorted(reasons.items(), key=lambda x: -sum(x[1].values())):
        print(f"  {sum(forms.values()):4d} {text}\n       {', '.join(f'{x} {n}' for x, n in sorted(forms.items()))}")
    print(f"  kinds of evidence with one reason that were several in step M177's record: {sum(len(x) > 1 for x in kinds.values())}")
    print("\nexcluded by the full tree, and by the short one")
    for (f, s), n in sorted(against.items()):
        print(f"  {n:4d} {f:5s} {s}")
    print(f"cases: full {sum(full)} in all, median {median(full):.0f}, most {max(full)}; short {sum(short)}, {median(short):.0f}, {max(short)}; fewer in {sum(x > y for x, y in zip(full, short, strict=True))}")
    print(f"fewer guards in the short one: {fewer}; most lines in an explanation: {longest}")
    print(f"unbounded, and so tried up to {FAR} and checked by the kernel alone too: {unbounded}")
    print("\ncontrol, wrong explanations and how many were noticed")
    for what, n in made.items():
        print(f"  {what}: {seen[what]} of {n}")
    if times:
        time_table([json.loads(x) for x in times.read_text().splitlines()], old)
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
    if wrong:
        sys.exit(1)


def time_table(rows: list[dict[str, Any]], old: dict[int, dict[str, Any]]) -> None:
    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}"

    print("\nms, median of five: middle, 95%, slowest")
    for name, mine in (("explained", [r for r in rows if old[r["index"]]["scope"]]), ("only a reason", [r for r in rows if not old[r["index"]]["scope"]])):
        print(f"  {name:14s} {len(mine):2d}  reply {shown([median(r['plainUs']) / 1000 for r in mine])}   explanation {shown([median(r['moreUs']) / 1000 for r in mine])}")
    late = [(median(r["moreUs"]) / 1000, r["key"]) for r in rows if median(r["moreUs"]) > 100_000]
    print(f"explanations over 100 ms: {len(late)}" + "".join(f"\n  {k}: {t:.0f}" for t, k in sorted(late, reverse=True)))


def main(args: list[str]) -> None:
    match args:
        case ["ask", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve())
        case ["time", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve())
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
