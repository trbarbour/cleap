#!/usr/bin/env python3
"""Step M226A: `#logic_neg_find` on queries that match on a number. PROTOCOL.md has the rules.

python3 scripts/m226a/check.py replies DIR             # DIR has what `scripts/m217a/check.py new` and `plain` have written
python3 scripts/m226a/check.py time DIR BEFORE         # four processes one after the other, nothing else running
python3 scripts/m226a/check.py again DIR BEFORE KEY... # these requests of step M217, in eight processes
"""

from __future__ import annotations

import dataclasses
import importlib.util
import json
import re
import statistics
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
ROOT = SCRIPTS.parent
ORDER = ("before", "after", "after", "before")


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


CHECK = load("m217a_check", SCRIPTS / "m217a" / "check.py")
STUDY, M211 = CHECK.STUDY, CHECK.M211
CASES = "the query matches on a number, and each alternative here has one of its cases:"


def answer(text: str) -> str:
    """What the reply says of today's request."""
    for line in text.splitlines():
        if line.startswith("has a result") or "has a result:" in line.split(", by the rule")[0]:
            return "yes"
        if line.startswith(("no result", "this value is excluded", "certified: no result", "excluded")):
            return "no"
    return "open"


def line_faults(r: Any, text: str) -> tuple[str, list[str]]:
    """How complete the line about `need` is, and its faults. The places of the alternatives aren't judged here: the cases are other ones than the query's."""
    k = max((int(x) for x in re.findall(r"^  alternative \d+ of (\d+):", text, re.MULTILINE)), default=len(r.query.ways))
    said = M211.read(text, r.need, k)
    if isinstance(said, str):
        return said, [] if M211.true(r.query, r.need, r.value) or said != "no change is needed" else ["a change is needed"]
    free = dataclasses.replace(r, query=dataclasses.replace(r.query, ways=(None,) * k))
    return M211.state(said), M211.judge(free, said)


def judged(r: Any, was: str, now: str) -> Iterator[str]:
    """What is wrong with a reply that isn't the recorded one."""
    true = M211.true(r.query, r.need, r.value)
    old, new = answer(was), answer(now)
    if new not in ("open", "yes" if true else "no"):
        yield f"says {new}"
    if old != "open" and new == "open":
        yield "an answer is lost"
    if (m := re.match(r"has a result: (\d+)", now)) and (int(m[1]) not in r.query.results(r.need) or (r.value is not None and int(m[1]) != r.value)):
        yield f"{m[1]} isn't the result"
    if CASES not in now:
        yield "another reply without cases"
    if r.changing:
        before, _ = line_faults(r, was)
        after, faults = line_faults(r, now)
        yield from faults
        if before == "complete" and after != "complete":
            yield "a complete line is lost"


def one(r: dict[str, Any]) -> str:
    """The reply of a record of step M202A, which may have a list of messages."""
    said = r.get("text", r.get("said"))
    if isinstance(said, str):
        return said
    assert isinstance(said, list)
    return "\n".join(str(x["text"]) for x in said)


def old_results(key: str) -> set[int]:
    """The results of the three older queries with a `match`, by their definitions: `capped(lo, hi)` in scripts/m154/HeldAny.lean, `cs` in A4Tests, `unreadSide` in M8Client."""
    if m := re.search(r"capped\((\d+), (\d+)\)", key):
        lo, hi = int(m[1]), int(m[2])
        return {a + b + (a > 0) for a in range(hi + 1) for b in range(hi + 1) if lo <= a + b <= hi}
    for place, rs in (("A4Tests.lean:188", set[int]()), ("A4Tests.lean:190", {1}), ("59 cs c0", set[int]()), ("60 cs c1", {1}), ("M8Tests.lean:44", set[int]()), ("585 unreadSide", set[int]())):
        if place in key:
            return rs
    raise AssertionError(key)


def old_faults(key: str, was: str, now: str) -> Iterator[str]:
    rs, asked_for = old_results(key), re.search(r"\) (\d+)$", key)
    value = int(asked_for[1]) if asked_for else None
    true = bool(rs) if value is None else value in rs
    if answer(now) != ("yes" if true else "no"):
        yield f"says {answer(now)}"
    if (m := re.match(r"has a result: (\d+)", now)) and int(m[1]) not in ({value} if value is not None else rs):
        yield f"{m[1]} isn't the result"
    if CASES not in now:
        yield "another reply without cases"


def replies(out: Path) -> bool:
    faults: list[str] = []
    print("set | requests | the same | now answered, open before | a line is now complete | the table's answer before | other")
    texts: dict[str, list[tuple[Any, str, str]]] = {}
    plain: dict[str, list[tuple[str, str, str]]] = {}
    for name, title in (("ask", "step M217"), ("again", "its numbers, asked directly")):
        held, now = M211.records(CHECK.DATA, name), M211.records(out, name)
        assert held.keys() == now.keys()
        texts[title] = [(STUDY.keyed(k), held[k]["sides"]["quick"]["text"], now[k]["now"]) for k in held]
    place = SCRIPTS / "m202a"
    m = load("m202a_measure", place / "measure.py")
    for what in ("asked", "sweep"):
        both = [{r["key"]: r for r in m.M202.M143.load(where / f"{what}.jsonl") if r["side"] == "now"} for where in (place / "data", out)]
        assert both[0].keys() == both[1].keys()
        plain[f"step M202A's {what}"] = [(k, one(was), one(both[1][k])) for k, was in both[0].items()]
    # `idle_match` has an unknown without a bound, and step M217's truth stopped at 40. The requests were chosen with that truth, so it is widened only now.
    STUDY.UP = range(200)
    M211.results.cache_clear()
    for title, rows in texts.items():
        counts = Counter[str]()
        for r, was, now in rows:
            if was == now:
                counts["the same"] += 1
                continue
            faults += [f"{r.key}: {f}" for f in judged(r, was, now)]
            table = answer(was) != "open" and was.startswith("asked")
            counts["table" if table else "answered" if answer(was) == "open" != answer(now) else "line" if r.changing and line_faults(r, was)[0] != line_faults(r, now)[0] else "other"] += 1
        print(f"{title} | {len(rows)} | " + " | ".join(str(counts[x]) for x in ("the same", "answered", "line", "table", "other")))
    for title, olds in plain.items():
        other = [x for x in olds if x[1] != x[2]]
        faults += [f"{k}: {f}" for k, was, now in other for f in old_faults(k, was, now)]
        known = sum(answer(was) != "open" for _, was, _ in other)
        print(f"{title} | {len(olds)} | {len(olds) - len(other)} | {len(other) - known} | 0 | {known} | 0")
    print(f"FAULTS: {len(faults)}")
    print("\n".join(faults[:40]))
    return not faults


@dataclasses.dataclass(frozen=True)
class Declared:
    name: str
    lean: str


@dataclasses.dataclass(frozen=True)
class Ask:
    query: Declared
    key: str
    lean: str


def declared(name: str, inputs: str, body: str) -> Declared:
    first = "".join(f"let {x} : N := free; " for x in inputs.split())
    return Declared(
        name,
        f"@[logic] def {name} : N := {first}{body}\n#guard_msgs (drop info, drop warning) in #logic_graph {name} public {inputs}\n"
        f"#guard_msgs (drop info) in #logic_neg_table {name} rules [guardAtom, letFree, guardsClash, alternatives]\n",
    )


def asked(q: Declared, kind: str, at: tuple[int, ...], value: int | None, changing: str | None) -> Ask:
    where = f"({q.name}.input {' '.join(map(str, at))})"
    term = f"replyAny (Request.any {where})" if value is None else f"reply (Request.value {where} (.ofNat {value}))"
    key = f"{kind} {q.name} {','.join(map(str, at))} {'any' if value is None else value} {'change' if changing else 'plain'}"
    return Ask(q, key, f'm211_ask "{key}" {f"{changing} " if changing else ""}ROUNDS {q.name}.{term} \u27e80, defaultSchedule, 2\u27e9\n')


UNDER = "@[logic] def under (a : N) : N \u2192 N\n  | .zero => a\n  | .succ w => let _before : N := under a w; w\n"
ONE = "(match {0} with | .zero => .zero | .succ p => p)"
VAIN = {
    "beside": "let b : N := free; atom!(n \u2264 b) &> atom!(b \u2264 9) &> ((atom!(2 * b = n + 9) &> b) <|> under n b)",
    "inside": "let b : N := free; atom!(n \u2264 b) &> atom!(b \u2264 9) &> (b <|> (match under n b with | .zero => .zero | .succ p => p))",
    "alone": "let b : N := free; atom!(n \u2264 b) &> atom!(b \u2264 9) &> under n b",
    "within": "let b : N := free; atom!(n \u2264 b) &> atom!(b \u2264 9) &> (match b with | .zero => under n b | .succ p => under n p)",
    "sixteen": "let a : N := free; let b : N := free; let c : N := free; let d : N := free; atom!(a \u2264 n) &> Cleap.Std.add "
    + f"{ONE.format('a')} (Cleap.Std.add {ONE.format('b')} (Cleap.Std.add {ONE.format('c')} {ONE.format('d')}))",
}


def own() -> list[Ask]:
    m = load("m226_measure", SCRIPTS / "m226" / "measure.py")
    out = []
    for q in m.M219.queries(13, 12):
        d = declared(q.name, "n m", m.M219.text(q.body))
        # Two requests may be the same.
        out += list({a.key: a for a in (asked(d, "match", r.inputs, r.value, r.changing) for r in m.M219.requests(13, q))}.values())
    for name, body in VAIN.items():
        d = declared(name, "n", body)
        out += [asked(d, "vain", (n,), v, x) for n, v, x in ((3, None, None), (3, 4, None), (12, None, "n"), (4, 3, "n"))]
    return out


def helped(rs: list[Any]) -> list[Any]:
    """With `under` in front of the first query that may need it."""
    first = next((r.query for r in rs if r.key.startswith("vain ")), None)
    if first is None:
        return rs
    with_ = Declared(first.name, UNDER + first.lean)
    return [dataclasses.replace(r, query=with_) if r.query is first else r for r in rs]


def processes(out: Path, before: Path, name: str, rs: list[Any], order: tuple[str, ...], rounds: int) -> dict[str, dict[str, list[list[int]]]]:
    got: dict[str, dict[str, list[list[int]]]] = {}
    for k, side in enumerate(order):
        M211.ROOT = before if side == "before" else ROOT
        said = M211.run(out, f"{name}{k}", [(r, r.lean) for r in rs], rounds)
        (out / f"{name}{k}.jsonl").write_text("".join(json.dumps({**x, "side": side}, ensure_ascii=False) + "\n" for x in said))
        for x in said:
            got.setdefault(x["key"], {}).setdefault(side, []).append(x["us"])
    return got


def slower(got: dict[str, dict[str, list[list[int]]]]) -> None:
    def ms(key: str, side: str) -> float:
        return statistics.median(u for us in got[key][side] for u in us) / 1000

    print("set | requests | milliseconds before: median, ninth tenth, longest | after | after less before: median, largest")
    for kind in dict.fromkeys(k.split(" ")[0] for k in got):
        mine = [k for k in got if k.startswith(kind + " ")]
        diff = [ms(k, "after") - ms(k, "before") for k in mine]
        print(f"{kind} | {len(mine)} | " + " | ".join(STUDY.tail([ms(k, s) for k in mine]) for s in ("before", "after")) + f" | {statistics.median(diff):.0f}, {max(diff):.0f}")
    print("more than 100 ms slower:")
    for k in got:
        if (d := ms(k, "after") - ms(k, "before")) > 100:
            print(f"  {k} | {ms(k, 'before'):.0f} | {ms(k, 'after'):.0f} | {d:.0f}")


def main(args: list[str]) -> None:
    match args:
        case ["replies", directory]:
            ok = replies(Path(directory).resolve())
        case ["time", directory, before]:
            out, ok = Path(directory).resolve(), True
            out.mkdir(parents=True, exist_ok=True)
            slower(processes(out, Path(before).resolve(), "own", helped(own()), ORDER, 2))
        case ["again", directory, before, *keys] if keys:
            out, ok = Path(directory).resolve(), True
            out.mkdir(parents=True, exist_ok=True)
            mine = {a.key: a for a in own()}
            slower(processes(out, Path(before).resolve(), "again", helped([mine.get(k) or STUDY.keyed(k) for k in keys]), ORDER * 2, 5))
        case _:
            sys.exit(__doc__)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
