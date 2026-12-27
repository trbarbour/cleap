#!/usr/bin/env python3
"""Step M138: step LU2's experiment again. PROTOCOL.md has the rules.

    python3 scripts/m138/measure.py typed DIR [SET …]   # what each request is and what is answered, as data; three processes
    python3 scripts/m138/measure.py judge DIR           # evidence put to other requests, and changed evidence; three processes
    python3 scripts/m138/measure.py time DIR REPEAT     # the commands timed, one process at a time; REPEAT is 0, 1 or 2
    python3 scripts/m138/measure.py pack DIR            # every record, compressed, into data/

First `lake build` here. `typed` comes first, since the others read its file. `summary.py` makes the tables.
"""

from __future__ import annotations

import json
import lzma
import random
import re
import subprocess
import sys
from collections.abc import Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "lu1")]
import inventory  # noqa: E402
import weeks as lu1  # type: ignore[import-not-found]  # noqa: E402

M33 = "b5119ef4"  # where step M33 read its 333 lines
BASE = "2d490bf5"  # main with `#logic_neg_find`
RUN = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
SCALES = (1, 4, 60)
WAYS = {"show": "#logic_neg_show", "find": "#logic_neg_find", "capped": "#logic_neg_capped", "show again": "#logic_neg_show", "find again": "#logic_neg_find"}
ORDERS = ("show", "find", "capped")


@dataclass(frozen=True)
class Request:
    """A request as Lean text, at the place where it stands."""

    key: str
    term: str
    scope: tuple[str, ...]
    module: str

    def at_place(self, commands: Iterable[str]) -> str:
        """The commands under the namespaces and `open` lines of the place."""
        spaces = [x.removeprefix("namespace ") for x in self.scope if x.startswith("namespace ")]
        return "\n".join(["section", *self.scope, *commands, *(f"end {x}" for x in reversed(spaces)), "end", ""])


def quoted(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def module(file: str) -> str:
    return file.removesuffix(".lean").replace("/", ".")


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Again\n" + "".join(f"import {m}\n" for m in sorted(set(modules))) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def rows(said: str, tag: str) -> list[dict[str, Any]]:
    return [json.loads(x.removeprefix(tag + "\t")) for x in said.splitlines() if x.startswith(tag + "\t")]


def write(path: Path, rs: Iterable[dict[str, Any]]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rs))


def load(path: Path) -> list[dict[str, Any]]:
    """The records of a file, or of its compressed copy (`data/`)."""
    text = path.read_text() if path.exists() else lzma.decompress(path.with_name(path.name + ".xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    """Every record, compressed, for the repository. `summary.py` reads both forms."""
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("typed", "subjects", "judged")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The requests


def places(commit: str) -> list[inventory.Place]:
    return [p for name, text in inventory.tree(commit) for p in inventory.places(name, text)]


def request(p: inventory.Place) -> Request:
    assert p.request is not None
    return Request(f"{p.file}:{p.line}:{p.query}.{'any' if p.any else 'value'}", f"{p.query}.reply{'Any' if p.any else ''} {p.request} {RUN}", p.scope, module(p.file))


def written(p: inventory.Place) -> tuple[str, bool, str, str | None]:
    return p.file, p.any, p.query, p.request


def distinct(ps: Iterable[inventory.Place]) -> dict[tuple[object, ...], inventory.Place]:
    """One place for each text and scope. The first one is kept."""
    out: dict[tuple[object, ...], inventory.Place] = {}
    for p in ps:
        if p.request is not None:
            out.setdefault((*written(p), p.scope), p)
    return out


def later() -> list[inventory.Place]:
    """What the files ask today and didn't ask when step M33 read them."""
    old = {written(p) for p in places(M33)}
    return [p for p in distinct(places(BASE)).values() if written(p) not in old]


CLIENT = "Cleap.Bridge.LU1Client"


def week(key: str, hours: Sequence[int]) -> Request:
    return Request(key, "ask ⟨" + ", ".join(map(str, hours)) + "⟩", (f"open {CLIENT}",), CLIENT)


def weeks(scale: int) -> list[Request]:
    return [week(f"x{scale} {w.name}", w.scaled(scale).hours) for w in lu1.weeks()]


def random_weeks() -> list[Request]:
    """20 weeks that no earlier step asked, from a fixed seed."""
    draw = random.Random(138)
    out: list[Request] = []
    for i in range(20):
        need = draw.randint(3, 11)
        days = [draw.randint(0, need) for _ in range(10)]
        # Each day can be covered, so what decides is the hours of the week.
        days[5:] = [max(b, need - a) + draw.randint(0, 2) for a, b in zip(days[:5], days[5:])]
        ada = draw.randint(2 * need, 3 * need)
        out.append(week(f"r{i}", (need, ada, 5 * need - ada + draw.randint(-1, 1), *days)))
    return out


def plans() -> list[Request]:
    """Step LU2's three questions about a given plan. `another` has choices."""
    base, good, bad = ("⟨" + ", ".join(map(str, x)) + "⟩" for x in (lu1.BASE, (2, 0, 0, 1, 2, 0, 2, 2, 1, 0), (1, 0, 0, 1, 2, 0, 2, 2, 1, 0)))
    asked = {"check good": f"check {base} {good}", "check bad": f"check {base} {bad}", "another": f"another {base} {good}"}
    return [Request(k, x, (f"open {CLIENT}",), CLIENT) for k, x in asked.items()]


def held() -> list[tuple[Request, bool]]:
    """Requests that no earlier step made, each with the right answer, found by trying all numbers."""
    space = "M138.HeldOut"

    def ask(query: str, inputs: Sequence[int], value: int | None, right: bool) -> tuple[Request, bool]:
        given = f"({query}.input {' '.join(map(str, inputs))})"
        term = f"{query}.replyAny (Request.any {given}) {RUN}" if value is None else f"{query}.reply (Request.value {given} (.ofNat {value})) {RUN}"
        return Request(f"{query}{tuple(inputs)} {'any' if value is None else value}", term, (f"open {space} Cleap.Bridge.NegTable",), "HeldOut"), right

    upto = range(70)
    out: list[tuple[Request, bool]] = []
    for n in (*range(10), 22, 61):
        a = {x for x in upto for y in upto if 3 * x + 5 * y == n}
        out += [ask("coins", (n,), v, bool(a) if v is None else v in a) for v in (None, 2)]
    for n, hi in ((29, 0), (29, 1), (29, 4), (30, 0), (31, 0), (31, 1), (59, 2), (61, 0)):
        b = {y for x in upto for y in upto for z in range(hi + 1) if 6 * x + 10 * y + 15 * z == n}
        out += [ask("packs", (n, hi), v, bool(b) if v is None else v in b) for v in (None, 1)]
    for need, ada, ben in ((9, 21, 5), (9, 20, 5), (10, 20, 10), (12, 28, 9), (60, 140, 35), (60, 100, 50)):
        a = {x for x in upto for y in upto if need <= 2 * x + 3 * y and 7 * x <= ada and 5 * y <= ben}
        out += [ask("shift", (need, ada, ben), v, bool(a) if v is None else v in a) for v in (None, 1)]
    for n in (0, 1, 2, 7, 10, 24):
        r = {v for x in upto for y in upto if 4 * x + 6 * y == n for v in (x, y)}
        out += [ask("either", (n,), v, bool(r) if v is None else v in r) for v in (None, 1)]
    for n in (0, 4, 7, 10, 13, 35):
        r = {x for x in upto if n in (5 * x, 7 * x)}
        out += [ask("split", (n,), v, bool(r) if v is None else v in r) for v in (None, 2)]
    return out


# The runs


def split(xs: Sequence[Request], jobs: int) -> list[Sequence[Request]]:
    return [xs[k::jobs] for k in range(jobs)]


def typed(out: Path, only: Sequence[str]) -> None:
    sets = {"places": [request(p) for p in distinct(places(M33)).values()], "later": [request(p) for p in later()],
            "weeks": [w for s in SCALES for w in weeks(s)], "held": [r for r, _ in held()], "held weeks": [*weeks(7), *random_weeks(), *weeks(10**12)[:5]],
            "plans": plans()}
    jobs = [(name, f"typed-{name}-{k}", part) for name, xs in sets.items() if not only or name in only for k, part in enumerate(split(xs, 3))]

    def one(job: tuple[str, str, Sequence[Request]]) -> list[dict[str, Any]]:
        name, file, part = job
        said = lean(out, file, [r.module for r in sets[name]], "".join(r.at_place([f"m138_typed {quoted(r.key)} {r.term}"]) for r in part))
        got = {r["key"]: r for r in rows(said, "TYPED")}
        # A command that Lean can't parse, such as one with `$x`, writes nothing.
        return [{"set": name, **got.get(r.key, {"key": r.key, "left out": "Lean can't parse it here"})} for r in part]

    with ThreadPoolExecutor(3) as pool:
        found = [r for rs in pool.map(one, jobs) for r in rs]
    kept = [r for r in load(out / "typed.jsonl") if r["set"] not in only] if only else []
    write(out / "typed.jsonl", [*kept, *found])
    print(f"{len(found)} requests")


def identity(r: dict[str, Any]) -> str:
    return json.dumps([r["query"], r["inputs"], r["value"], r["supplied"], r["listing"]], ensure_ascii=False)


def unique(out: Path, name: str) -> list[dict[str, Any]]:
    """The first request of each identity, among those that Lean can ask."""
    seen: dict[str, dict[str, Any]] = {}
    for r in load(out / "typed.jsonl"):
        if r["set"] == name and "query" in r:
            seen.setdefault(identity(r), r)
    return list(seen.values())


def requests(name: str) -> dict[str, Request]:
    match name:
        case "places":
            return {r.key: r for r in map(request, distinct(places(M33)).values())}
        case "later":
            return {r.key: r for r in map(request, later())}
        case "held":
            return {r.key: r for r, _ in held()}
    raise ValueError(name)


def judge(out: Path) -> None:
    """Each answer of the search against the requests of the same query at the same place in a file, and changed. The weeks at one size, and one week at three sizes."""
    groups: dict[tuple[object, ...], list[Request]] = {}
    for name in ("places", "held"):
        texts = requests(name)
        for r in unique(out, name):
            if "direct" in r["find"]:
                q = texts[r["key"]]
                groups.setdefault((q.module, q.scope, r["query"]), []).append(q)
    alone = [week(f"x{s} {w.name}", w.scaled(s).hours) for w in lu1.weeks() if w.name in ("base", "adaThu-1", "benWeek-1") for s in SCALES]
    jobs = [*groups.values(), weeks(1), alone]

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = [(i, g) for i, g in enumerate(jobs) if i % 3 == k]
        body = "".join(g[0].at_place([f'm138_judge "{i}" [{", ".join(r.term for r in g)}]']) for i, g in part)
        said = lean(out, f"judge-{k}", [r.module for _, g in part for r in g], body)
        subjects, judged = rows(said, "SUBJECT"), rows(said, "JUDGED")
        assert len(subjects) == sum(len(g) for _, g in part), f"judge-{k}: see its log"
        return [{**s, "request": jobs[int(s["key"])][s["i"]].key} for s in subjects], judged

    with ThreadPoolExecutor(3) as pool:
        parts = list(pool.map(one, range(3)))
    write(out / "subjects.jsonl", [s for p in parts for s in p[0]])
    write(out / "judged.jsonl", [j for p in parts for j in p[1]])
    print(f"{sum(len(p[1]) for p in parts)} verdicts")


def turned(xs: Sequence[str], k: int) -> list[str]:
    k %= len(xs)
    return [*xs[k:], *xs[:k]]


def clocked(out: Path, name: str, rs: Sequence[Request], ways: Sequence[str], repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    warm = "".join(week("", lu1.BASE).at_place([f"m138_time \"\" {WAYS[w]} {week('', lu1.BASE).term}"]) for w in ORDERS)
    body = "".join(r.at_place(f"m138_time {quoted(f'{w}|{r.key}')} {WAYS[w]} {r.term}" for w in turned(ways, i + repeat)) for i, r in enumerate(rs))
    said = rows(lean(out, f"time-{name}-{repeat}", [CLIENT, *(r.module for r in rs)], warm + body), "TIME")
    runs = []
    for r in said[len(ORDERS):]:
        way, _, key = r["key"].partition("|")
        [m] = r["said"]
        runs.append({"set": name, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "error": m["error"], "text": m["text"]})
    assert len(runs) == len(rs) * len(ways), f"{name}: {len(runs)} runs"
    write(out / f"time-{name}-{repeat}.jsonl", runs)
    print(f"{name}, repeat {repeat}: {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def timed(out: Path, repeat: int) -> None:
    texts = requests("places")
    clocked(out, "places", [texts[r["key"]] for r in unique(out, "places")], tuple(WAYS), repeat)
    clocked(out, "held", list(requests("held").values()), tuple(WAYS), repeat)
    clocked(out, "plans", plans(), (*ORDERS, "find again"), repeat)
    for s in turned([str(s) for s in SCALES], repeat):
        clocked(out, f"weeks x{s}", weeks(int(s)), (*ORDERS, "find again"), repeat)
    if repeat == 0:
        clocked(out, "weeks random", random_weeks(), ORDERS, repeat)
        clocked(out, "weeks x7", weeks(7), ORDERS, repeat)
        clocked(out, "weeks x10^12", weeks(10**12), ("find", "find again"), repeat)


def main(args: list[str]) -> None:
    match args:
        case ["typed", directory, *only]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            typed(Path(directory).resolve(), only)
        case ["judge", directory]:
            judge(Path(directory).resolve())
        case ["pack", directory]:
            pack(Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
