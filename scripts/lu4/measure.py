#!/usr/bin/env python3
"""Step LU4: `#logic_neg_find` beside `#logic_neg_show`, each as a user calls it.

    python3 scripts/lu4/measure.py run DIR       # writes DIR/runs.tsv and DIR/said.jsonl, one line for each run
    python3 scripts/lu4/measure.py tables DIR    # the tables of doc/reports/REPORT-LU4.md, from DIR/runs.tsv

First `lake build` here. Two Lean processes run at once. A request is asked by both commands, one after the other in one process, and the first one changes from request to request.

Fixed before anything was timed:

- Requests: the 26 weeks of step LU1 with hours times 1, 4 and 60, once. Every place with a closed request in scripts/m33/Client.lean, three times. The hard ones below, once.
- Gate: every week as scripts/lu1/weeks.py counts it. No request on which the commands say yes and no. No answer of `#logic_neg_show` that `#logic_neg_find` doesn't have.
- By the 100 ms rule, every request with a median more than 100 ms above `#logic_neg_show`'s is named.
"""

from __future__ import annotations

import json
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import astuple, dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lu1"))
import weeks as lu1  # noqa: E402

COMMANDS = ("show", "find")
JOBS = 2
REPEATS = 3
RUN = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
STARTS = {"has a result": "yes", "certified": "no", "excluded": "no", "no result": "no", "this value is excluded": "no", "unanswered": "open", "unattainable": "open"}
ASKED = "asked the query's table, as `#logic_neg_show` does, since "


@dataclass(frozen=True)
class Run:
    group: str
    key: str
    command: str
    us: int
    verdict: str
    """`direct`, or the reason for asking the table. `-` for `#logic_neg_show`."""
    way: str


def verdict(text: str, error: bool) -> str:
    if error:
        return "limit" if re.search("heartbeats|recursion depth", text) else "error"
    return next(v for start, v in STARTS.items() if text.startswith(start))


def read(line: str) -> tuple[Run, str]:
    r = json.loads(line)
    group, command, key = r["key"].split("|", 2)
    [m] = r["said"]
    text, way = m["text"], "-"
    if command == "find" and not m["error"]:
        way = "direct"
        if text.startswith(ASKED):
            way, _, text = text.removeprefix(ASKED).partition(":\n")
    return Run(group, key, command, r["us"], verdict(text, m["error"]), way), m["text"]


def timed(group: str, key: str, turn: int, request: str, within: str = "") -> str:
    k = turn % 2
    key = key.replace("\\", "\\\\").replace('"', '\\"')
    return "".join(f'{within}lu4_time "{group}|{c}|{key}" #logic_neg_{c} {request}\n' for c in COMMANDS[k:] + COMMANDS[:k])


def weeks() -> list[str]:
    asked = [timed(f"weeks {s}", w.name, i, "ask ⟨" + ", ".join(map(str, w.scaled(s).hours)) + "⟩") for s in (1, 4, 60) for i, w in enumerate(lu1.weeks())]
    return ["import Clock\nimport Cleap.Bridge.LU1Client\nopen Cleap.Bridge.LU1Client\n" + "".join(asked[k::JOBS]) for k in range(JOBS)]


def places() -> list[str]:
    """The requests of the checked-in files, as step LU2 read them."""
    text = (HERE.parent / "m33" / "Client.lean").read_text()
    imports = "\n".join(re.findall(r"^import (?!Request).*$", text, re.M))
    sections: list[str] = []
    turn = 0
    for n, x in enumerate(text.split("\n"), 1):
        if x == "section":
            sections.append("")
        if not sections or x.startswith(("client_requests", "set_option m33")):
            continue
        m = re.fullmatch(r"(open .* in )?client_(any|value) (\S+) (.*)", x)
        if m is None:
            sections[-1] += x + "\n"
        else:
            reply = "replyAny" if m[2] == "any" else "reply"
            sections[-1] += "".join(timed("places", f"{n} {m[3]} {m[4]}", turn + i, f"{m[3]}.{reply} {m[4]} {RUN}", m[1] or "") for i in range(REPEATS))
            turn += 1
    return [f"import Clock\n{imports}\n" + "\n".join(sections[k::JOBS]) for k in range(JOBS)]


def hard() -> list[str]:
    """Step M39's family `2c·a = 2c·b + c`, which cost step M30 up to 105 s; large inputs; a long value."""
    out = "import Clock\nimport Cleap.Bridge.M2Client\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M2Client\n"
    table = "\n#logic_neg_table {0} rules [guardAtom, letFree, guardsClash, parity]\n"
    for i, c in enumerate((1, 1000, 100_000, 1_000_000, 10**30)):
        q = f"big{i}"
        out += f"@[logic] def {q} : N :=\n  let a : N := free; let b : N := free; atom!({2 * c} * a = {2 * c} * b + {c}) &> a\n#logic_graph {q}{table.format(q)}"
        out += timed("hard", f"2c·a = 2c·b + c, c = {c}", i, f"{q}.replyAny (Request.any {q}.input) {RUN}")
        q = f"odd{i}"
        out += f"@[logic] def {q} : N :=\n  let a : N := free; let b : N := free; atom!({2 * c + 1} * a = {2 * c} * b + {c}) &> atom!(a + 1 ≤ {c}) &> a\n#logic_graph {q}{table.format(q)}"
        out += timed("hard", f"(2c+1)·a = 2c·b + c with a < c, c = {c}", i, f"{q}.replyAny (Request.any {q}.input) {RUN}")
    out += "@[logic] def spare : N :=\n  let lo : N := free; let _z : N := free; let a : N := free; atom!(lo ≤ a) &> a\n#logic_graph spare public lo _z" + table.format("spare")
    for i, n in enumerate((10**3, 10**30)):
        out += timed("hard", f"an input that no guard reads, {n}", i, f"spare.replyAny (Request.any (spare.input 2 {n})) {RUN}")
    for i, n in enumerate((300, 3000, 10_000, 10**30)):
        out += timed("hard", f"an input that a guard reads, {n}", i, f"between.replyAny (Request.any (between.input 1 {n})) full")
        out += timed("hard", f"a requested value, {n}", i, f"between.reply (Request.value (between.input 1 3) (.ofNat {n})) full")
    return [out]


def run(out: Path) -> None:
    def lean(name: str, text: str) -> str:
        path = out / f"{name}.lean"
        path.write_text(text)
        r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
        if r.returncode:
            sys.exit(r.stdout[-3000:] + r.stderr[-3000:])
        return r.stdout

    jobs = [(f"{f.__name__}{i}", text) for f in (weeks, places, hard) for i, text in enumerate(f())]
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda job: lean(*job), jobs))
    runs = [read(line.removeprefix("TIME\t")) for line in said.splitlines() if line.startswith("TIME\t")]
    (out / "runs.tsv").write_text("".join("\t".join(map(str, astuple(r))) + "\n" for r, _ in runs))
    (out / "said.jsonl").write_text("".join(json.dumps([r.group, r.key, r.command, text], ensure_ascii=False) + "\n" for r, text in runs))
    print(f"{len(runs)} runs")


def spread(xs: list[float]) -> str:
    s = sorted(xs)
    return f"median {statistics.median(s):6.0f}  95% {s[int(0.95 * (len(s) - 1))]:6.0f}  most {s[-1]:6.0f}  sum {sum(s) / 1000:6.1f} s"


def tables(out: Path) -> None:
    groups: dict[str, dict[str, dict[str, list[Run]]]] = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    for line in (out / "runs.tsv").read_text().splitlines():
        group, key, command, us, said, way = line.split("\t")
        groups[group][key][command].append(Run(group, key, command, int(us), said, way))
    truth = {w.name: "yes" if lu1.possible(w) else "no" for w in lu1.weeks()}
    wrong: list[str] = []
    for group, asked in groups.items():
        closed = {k: r for k, r in asked.items() if any(x.verdict != "error" for x in r["show"])}
        print(f"\n{group}: {len(closed)} requests" + (f"; {len(asked) - len(closed)} others aren't closed terms" if len(closed) < len(asked) else ""))
        ms = {k: {c: statistics.median(x.us for x in r[c]) / 1000 for c in COMMANDS} for k, r in closed.items()}
        for c in COMMANDS:
            said = Counter(r[c][0].verdict for r in closed.values())
            print(f"  {c}  {said['yes']:4d} yes{said['no']:4d} no{said['open']:4d} open{said['limit']:4d} at a limit; ms: {spread([m[c] for m in ms.values()])}")
        for way, n in Counter(r["find"][0].way for r in closed.values()).most_common():
            print(f"    {n:4d} {way}")
        for k, r in closed.items():
            if any(len({x.verdict for x in r[c]}) > 1 for c in COMMANDS):
                wrong.append(f"{group}, {k}: the repeats differ")
            show, find = r["show"][0].verdict, r["find"][0].verdict
            if group.startswith("weeks") and find != truth[k]:
                wrong.append(f"{group}, {k}: {find}, but {truth[k]} is right")
            if show in ("yes", "no") and find != show:
                wrong.append(f"{group}, {k}: show says {show}, find {find}")
            if group == "hard":
                print(f"    {k}: show {show} {ms[k]['show']:.0f} ms, find {find} {ms[k]['find']:.0f} ms ({r['find'][0].way})")
            elif ms[k]["find"] > ms[k]["show"] + 100:
                print(f"    slower: {k}: {ms[k]['show']:.0f} ms, {ms[k]['find']:.0f} ms")
    print("\nwrong or lost: " + ("none" if not wrong else "\n  " + "\n  ".join(wrong)))


def main(args: list[str]) -> None:
    match args:
        case ["run", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            run(Path(out).resolve())
        case ["tables", out]:
            tables(Path(out))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
