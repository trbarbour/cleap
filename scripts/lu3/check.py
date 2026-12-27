#!/usr/bin/env python3
"""Step LU3: the questions of PROTOCOL.md about the desk, asked of both commands, beside a count of all plans that doesn't use Lean.

    python3 scripts/lu3/check.py run DIR [PART]   # writes DIR/runs.jsonl; with PART, only the groups whose name has it
    python3 scripts/lu3/check.py tables DIR        # checks every answer and prints the report's tables

First `lake build` here. Two Lean processes run at once.
"""

from __future__ import annotations

import itertools
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMMANDS = ("find", "show")
JOBS = 2
DAYS = ("Mon", "Tue", "Wed", "Thu")
CELLS = tuple(p + d for p in "abc" for d in DAYS)
Row = tuple[int, ...]


@dataclass(frozen=True)
class Desk:
    need: Row
    week: Row
    """Ada, Ben, Cyn."""
    budget: int
    least: Row
    most: Row
    """Ada's four days, then Ben's, then Cyn's."""

    def times(self, m: int) -> Desk:
        def f(xs: Row) -> Row:
            return tuple(m * x for x in xs)
        return Desk(f(self.need), f(self.week), m * self.budget, f(self.least), f(self.most))

    def lean(self) -> str:
        need = ", ".join(f"need{d} := {n}" for d, n in zip(DAYS, self.need))
        week = ", ".join(f"{p} := {n}" for p, n in zip(("ada", "ben", "cyn"), self.week))
        return f"({{ {need}, {week}, budget := {self.budget}, least := {hours(self.least)}, most := {hours(self.most)} }} : Desk)"

    def allows(self, p: Row) -> bool:
        return (all(lo <= x <= hi for lo, x, hi in zip(self.least, p, self.most)) and all(sum(p[d::4]) >= self.need[d] for d in range(4))
                and all(sum(p[4 * i:4 * i + 4]) <= self.week[i] for i in range(3)) and cost(p) <= self.budget)

    def only(self, guards: set[int]) -> Desk:
        """The desk with these guards alone, by the query's numbers. More hours than all days need together never help, so that is as good as no limit."""
        free = sum(self.need) + max(self.least)
        return Desk(tuple(n if 25 + i in guards else 0 for i, n in enumerate(self.need)), tuple(n if 29 + i in guards else 4 * free for i, n in enumerate(self.week)),
                    self.budget if 32 in guards else 36 * free, tuple(n if 1 + 2 * i in guards else 0 for i, n in enumerate(self.least)),
                    tuple(n if 2 + 2 * i in guards else free for i, n in enumerate(self.most)))


def hours(p: Row) -> str:
    return "⟨" + ", ".join(map(str, p)) + "⟩"


def cost(p: Row) -> int:
    return 3 * sum(p[:4]) + 2 * sum(p[4:])


def possible(d: Desk) -> bool:
    """Day by day, all totals of the three people that some choice of hours reaches. A total that another one undercuts for everybody is dropped, since hours are only ever limited from above there."""
    totals: set[Row] = {(0, 0, 0)}
    for day in range(4):
        spans = [range(d.least[i + day], d.most[i + day] + 1) for i in (0, 4)]
        lo, hi = d.least[8 + day], d.most[8 + day]
        # Cyn does what is left, since more never helps.
        ways: set[Row] = {(a, b, c) for a, b in itertools.product(*spans) if (c := max(lo, d.need[day] - a - b)) <= hi}
        ways = lowest(ways)
        sums: set[Row] = {(x[0] + y[0], x[1] + y[1], x[2] + y[2]) for x in totals for y in ways}
        totals = lowest({t for t in sums if t[0] <= d.week[0] and t[1] <= d.week[1] and t[2] <= d.week[2] and 3 * t[0] + 2 * (t[1] + t[2]) <= d.budget})
    return bool(totals)


def lowest(xs: set[Row]) -> set[Row]:
    """Without the ones that another one undercuts. For each first two numbers the least third one is kept, and then what isn't above a neighbour."""
    best: dict[Row, int] = {}
    for a, b, c in xs:
        best[a, b] = min(c, best.get((a, b), c))
    return {(a, b, c) for (a, b), c in best.items() if best.get((a - 1, b), c + 1) > c and best.get((a, b - 1), c + 1) > c}


def put(xs: Row, **changes: int) -> Row:
    return tuple(changes.get(c, x) for c, x in zip(CELLS, xs))


BASE = Desk((6, 4, 7, 5), (9, 8, 8), 52, put((0,) * 12, bWed=3), (4, 3, 4, 2, 3, 0, 3, 4, 2, 4, 3, 2))
SHOWN: Row = (1, 3, 1, 1, 3, 0, 3, 2, 2, 1, 3, 2)
"""The plan that `#logic_neg_find` showed for the base while the client was written."""
DESKS = {
    "base": BASE,
    "D1 Cyn away on Tuesday": replace(BASE, most=put(BASE.most, cTue=0)),
    "D2 Wednesday needs 10": replace(BASE, need=(6, 4, 10, 5)),
    "D3 budget 49": replace(BASE, budget=49),
    "D4 Ada at least 2 on Thursday": replace(BASE, least=put(BASE.least, aThu=2)),
    "H1 Ben away on Thursday": replace(BASE, most=put(BASE.most, bThu=0)),
    "H2 Monday needs 9": replace(BASE, need=(9, 4, 7, 5)),
    "H3 budget 50": replace(BASE, budget=50),
    "H4 Cyn away on Monday": replace(BASE, most=put(BASE.most, cMon=0)),
    "H5 Ben 2 on Wednesday, Cyn at most 6": replace(BASE, least=put(BASE.least, bWed=2), most=put(BASE.most, bWed=2), week=(9, 8, 6)),
}

RAISED = (("value of a sum", "Ada 7 in all", "find"), ("value of a sum", "Ada 9 in all", "find"))
"""Raising the limits for a question about the desk itself isn't tried here: `#logic_neg_show` then runs out of memory at 14 GB, and so does "another, by choices" where there is only one plan."""


@dataclass(frozen=True)
class Ask:
    group: str
    key: str
    lean: str
    truth: bool
    desk: Desk | None = None
    """For the plan or the guards that are shown."""
    commands: tuple[str, ...] = COMMANDS
    given: frozenset[int] = frozenset()
    """Guards of `desk` that stand for a requested value. A "no" may use them without naming them."""
    besides: Row | None = None
    """A plan that must not be shown."""
    limits: str = ""
    """Lean's limits set higher for this one, as its message advises."""


def moved(d: Desk, p: Row) -> list[tuple[str, Desk]]:
    out: list[tuple[str, Desk]] = []
    for i, c in enumerate(CELLS):
        if p[i]:
            out.append((f"{c} less", replace(d, most=put(d.most, **{c: min(d.most[i], p[i] - 1)}))))
        out.append((f"{c} more", replace(d, least=put(d.least, **{c: max(d.least[i], p[i] + 1)}))))
    return out


def with_total(d: Desk, h: int) -> bool:
    """Whether Ada can have exactly `h` hours in all: her four numbers are tried one by one."""
    spans = [range(d.least[i], d.most[i] + 1) for i in range(4)]
    return any(possible(replace(d, least=(*xs, *d.least[4:]), most=(*xs, *d.most[4:]))) for xs in itertools.product(*spans) if sum(xs) == h)


def asks() -> list[Ask]:
    out = [Ask(f"desks x{m}", k, f"{d.times(m).lean()}.plan", possible(d.times(m)), d.times(m)) for m in (1, 4) for k, d in DESKS.items()]
    for h in (0, 2, 4):
        d = replace(BASE, least=put(BASE.least, aMon=h), most=put(BASE.most, aMon=h))
        out.append(Ask("value", f"Ada {h} on Monday", f"base.adaMonday {h}", possible(d), d, given=frozenset({1, 2})))
    out += [Ask("value of a sum", f"Ada {h} in all", f"LU3Repeat.hours base {h}", with_total(BASE, h)) for h in (7, 9)]
    d1 = DESKS["D1 Cyn away on Tuesday"]
    out.append(Ask("rule left out", "D1", f"{d1.lean()}.bare", possible(d1), d1))
    fixed = replace(BASE, least=SHOWN, most=SHOWN)
    for name, d in (("base", BASE), ("only one plan", fixed)):
        parts = moved(d, SHOWN)
        out.append(Ask("another, by choices", name, f"LU3Repeat.another {d.lean()} {hours(SHOWN)}", any(possible(x) for _, x in parts), d, besides=SHOWN))
        out += [Ask(f"another, by bounds: {name}", k, f"{x.lean()}.plan", possible(x), x, ("find",)) for k, x in parts]
    # Thursday alone: 5 hours are needed, Ada and Ben have 2 each. Both queries are meant to say no.
    out += [Ask("brackets", q, f"LU3Repeat.{q}.replyAny (Request.any (LU3Repeat.{q}.input 5 2 {mb})) LU3Repeat.run{q.title()}", mb == 4) for q in ("tight", "loose") for mb in (2, 4)]
    higher = "set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in "
    out += [replace(a, group="limits raised", key=f"{a.group}: {a.key}", commands=(c,), limits=higher) for g, k, c in RAISED for a in out if (a.group, a.key) == (g, k)]
    return out


def run(out: Path, part: str) -> None:
    lines = [f'lu4_time "{i}|{c}" {a.limits}#logic_neg_{c} {a.lean}\n' for i, a in enumerate(asks()) if part in a.group for c in a.commands]
    head = "import Clock\nimport Repeat\nopen Cleap.Bridge.LU3Client Cleap.Bridge.NegTable\n"

    def lean(k: int) -> str:
        path = out / f"asks{k}.lean"
        path.write_text(head + "".join(lines[k::JOBS]))
        r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
        if r.returncode:
            sys.exit(r.stdout[-3000:] + r.stderr[-3000:])
        return r.stdout

    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lean, range(JOBS)))
    rows = sorted((json.loads(x.removeprefix("TIME\t")) for x in said.splitlines() if x.startswith("TIME\t")), key=lambda r: int(r["key"].split("|")[0]))
    assert len(rows) == len(lines)
    (out / "runs.jsonl").write_text("".join(json.dumps({"ask": (a := asks()[int(r["key"].split("|")[0])]).group + ": " + a.key, "command": r["key"].split("|")[1],
                                                        "index": int(r["key"].split("|")[0]), "ms": r["us"] // 1000, "said": r["said"][0]["text"]}, ensure_ascii=False) + "\n" for r in rows))


def verdict(text: str) -> str:
    text = re.sub(r"^asked the query's table.*?:\n", "", text)
    for v, starts in {"yes": ("has a result",), "no": ("no result", "this value is excluded", "certified", "excluded"), "open": ("unanswered",), "limit": ("(deterministic) timeout", "maximum recursion")}.items():
        if text.startswith(starts):
            return v
    raise AssertionError(text)


def tables(out: Path) -> None:
    all_asks = asks()
    wrong = 0
    checked = {"plans": 0, "conflicts": 0}
    group = ""
    for line in (out / "runs.jsonl").read_text().splitlines():
        r = json.loads(line)
        a = all_asks[r["index"]]
        said = verdict(r["said"])
        problem = "" if said in ("open", "limit") or (said == "yes") == a.truth else "  WRONG"
        found = {k: int(v) for k, v in re.findall(r"([abc](?:Mon|Tue|Wed|Thu)) = (\d+)", r["said"])}
        if a.desk and said == "yes":
            checked["plans"] += 1
            plan = tuple(found[c] for c in CELLS)
            result = re.search(r"has a result: (\d+)", r["said"])
            if not a.desk.allows(plan) or plan == a.besides or not result or int(result[1]) != plan[0]:
                problem += "  NOT A PLAN"
        guards = {int(g) for g in re.findall(r"^  guard (\d+):", r["said"], re.M)}
        if a.desk and said == "no" and guards:
            checked["conflicts"] += 1
            if possible(a.desk.only(guards | a.given)):
                problem += "  NOT A CONFLICT"
        wrong += bool(problem)
        if a.group != group:
            group = a.group
            print(f"\n{group}")
        way = "table" if r["said"].startswith("asked the query's table") else ""
        print(f"  {a.key:40s} {r['command']}  {said:5s} {r['ms']:6d} ms  {way:5s} {'guards ' + ' '.join(map(str, sorted(guards))) if guards and r['command'] == 'find' else ''}{problem}")
    print(f"\nwrong: {wrong}; plans put into the constraints again: {checked['plans']}; conflicts checked by themselves: {checked['conflicts']}")


def main(args: list[str]) -> None:
    match args:
        case ["run", out, *part]:
            Path(out).mkdir(parents=True, exist_ok=True)
            run(Path(out).resolve(), "".join(part))
        case ["tables", out]:
            tables(Path(out))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
