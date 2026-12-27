#!/usr/bin/env python3
"""Step M147: large requested values. PROTOCOL.md has the rules.

    python3 scripts/m147/measure.py phases OUT.jsonl    # each request in a process of its own, step by step
    python3 scripts/m147/measure.py time OUT.jsonl      # the whole commands, five runs of each
    python3 scripts/m147/measure.py tables scripts/m147/data    # summary.txt; first `xz` the two files

First `lake build` here."""

from __future__ import annotations

import json
import lzma
import os
import signal
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SECONDS, BYTES = 120, 4 * 2**30
SIZES = (3, 300, 3000, 10000, 10**30)
HEAD = """import Phases
open Cleap.Bridge.NegTable Cleap.Bridge.M2Client Cleap.Bridge.M7Client Cleap.Bridge.M147Wanted Cleap.Source Cleap.Tests.M115Tests
def big : Nat := {n}
def bigValue : Val .nat := .ofNat {n}
def chain : Nat → Val .nat | 0 => .nzero | n + 1 => .succ (chain n)
"""


@dataclass(frozen=True)
class Ask:
    group: str
    size: int
    """What `big` is."""
    term: str
    right: str
    """yes, no, undefined, or "" where it isn't known."""


def value(inputs: str, v: str, proof: str = "") -> str:
    return f"between.reply (Request.value (between.input {inputs}) {v}{proof}) full"


FORMS: dict[str, Callable[[int], str]] = {
    "a number": lambda n: f"(.ofNat {n})",
    "a successor": lambda n: f"(.succ (.ofNat {n - 1}))",
    "a sum": lambda n: f"(.ofNat ({n // 2} + {n - n // 2}))",
    "a named number": lambda n: "(.ofNat big)",
    "a named value": lambda n: "bigValue",
    "only countable": lambda n: f"(chain {n})",
}
MADE: dict[str, Callable[[str], str]] = {
    "as it is": lambda v: value("1 2", v),
    "total_value": lambda v: value("1 2", v, " (h := by total_value)"),
    "the lemma": lambda v: value("1 2", v, " (h := isTotal_ofNat _)"),
}


def asks() -> Iterator[Ask]:
    n30 = 10**30
    near = f"(.ofNat ({10}^30))"
    for t in (f"spare.replyAny (Request.any (.cons {near} (.cons (.succ (.succ .nzero)) .nil))) run",
              f"spare.replyAny (Request.any (.cons {near} (.cons (.ofNat 2) .nil))) run",
              f"spare.reply (Request.value (.cons {near} (.cons (.succ (.succ .nzero)) .nil)) (.ofNat 4)) run",
              f"between.replyAny (Request.any (.cons (.succ {near}) (.cons (.succ .nzero) .nil))) full"):
        yield Ask("M138: a large input", n30, t, "yes")
    for n in SIZES:
        yield Ask("input, any result", n, f"between.replyAny (Request.any (between.input {n} {n + 1})) full", "yes")
        yield Ask("input, the value 2", n, value(f"{n} {n + 1}", "(.ofNat 2)"), "no")
        for form, f in FORMS.items():
            if form == "only countable" and n > 10**6:
                continue
            for made, g in MADE.items():
                if made != "the lemma" or form in ("a number", "a sum", "a named number", "a named value"):
                    yield Ask(f"value, {form}, {made}", n, g(f(n)), "no")
        yield Ask("value, a number, structure written out", n, f"between.reply ⟨between.input 1 2, .ofNat {n}, .ofNat {n}, none, false⟩ full", "no")
        yield Ask("value and input, as it is", n, value(f"1 {n}", f"(.ofNat {n})"), "yes")
        yield Ask("value and input, total_value", n, value(f"1 {n}", f"(.ofNat {n})", " (h := by total_value)"), "yes")
        yield Ask("value of a sum, total_value", n, f"odd.reply (Request.value (odd.input 1) (.ofNat {n}) (h := by total_value)) runO", "yes" if n % 2 else "no")
    for v in (".bot", "(.succ .bot)"):
        for made in ("as it is", "total_value"):
            yield Ask(f"undefined value {v}, {made}", 3, MADE[made](v), "undefined")
    v30 = f"(.ofNat {n30})"
    for made, proof in (("structure", ""), ("total_value", " (h := by total_value)")):
        inp = "(.cons .bot (.cons (.ofNat 3) .nil))"
        t = f"between.reply ⟨{inp}, {v30}, .ofNat {n30}, none, false⟩ full" if not proof else f"between.reply (Request.value {inp} {v30}{proof}) full"
        yield Ask(f"undefined input, large value, {made}", n30, t, "undefined")


def watched(text: str) -> tuple[str, str, int]:
    """What Lean says, how it ended, and the most memory that it had. It is stopped from outside at the limits."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(text)
    out = tempfile.TemporaryFile("w+")
    p = subprocess.Popen(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", f.name], cwd=HERE, stdout=out, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    begun, most, end = time.monotonic(), 0, "ended"
    while p.poll() is None:
        most = max(most, memory(p.pid))
        if most > BYTES or time.monotonic() - begun > SECONDS:
            end = "stopped: memory" if most > BYTES else "stopped: time"
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
            break
        time.sleep(0.02)
    out.seek(0)
    os.unlink(f.name)
    return out.read(), end, most


def memory(pid: int) -> int:
    """`lake env` becomes Lean, so this is one process."""
    try:
        return int(Path(f"/proc/{pid}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    except (FileNotFoundError, ProcessLookupError, IndexError):
        return 0


def tagged(said: str, tag: str) -> list[dict[str, Any]]:
    return [json.loads(x.removeprefix(tag + "\t")) for x in said.splitlines() if x.startswith(tag + "\t")]


def phases(out: Path) -> None:
    with out.open("w") as f:
        for a in asks():
            said, end, most = watched(HEAD.format(n=a.size) + f'm147_phases "" {a.term}\n')
            steps = [{k: v for k, v in s.items() if k != "key"} for s in tagged(said, "STEP")]
            assert steps or end != "ended", said
            f.write(json.dumps({"group": a.group, "size": a.size, "term": a.term, "right": a.right, "end": end, "MB": most // 2**20, "steps": steps}, ensure_ascii=False) + "\n")
            f.flush()


COMMANDS = {"find": "#logic_neg_find", "show": "#logic_neg_show"}


def timed(out: Path) -> None:
    with out.open("w") as f:
        for a in asks():
            warm = "".join(f'm147_time "warm" {c} between.reply ⟨between.input 1 2, .ofNat 5, .ofNat 5, none, false⟩ full\n' for c in COMMANDS.values())
            for w, c in COMMANDS.items():
                if a.group.endswith("the lemma"):
                    continue
                said, end, most = watched(HEAD.format(n=a.size) + warm + f'm147_time "it" {c} {a.term}\n' * 5)
                runs = [r for r in tagged(said, "TIME") if r["key"] == "it"]
                f.write(json.dumps({"group": a.group, "size": a.size, "right": a.right, "way": w, "end": end, "MB": most // 2**20,
                                    "runs": [{"us": r["us"], "beats": r["beats"], "said": r["said"]} for r in runs]}, ensure_ascii=False) + "\n")
                f.flush()


def load(p: Path) -> list[dict[str, Any]]:
    return [json.loads(x) for x in lzma.open(p, "rt", encoding="utf-8")]


def answer(said: list[dict[str, Any]]) -> str:
    text = said[0]["text"] if said else ""
    if said and said[0]["error"]:
        return "fails: depth" if "maximum recursion depth" in text else "fails: heartbeats" if "timeout" in text else "refused" if "isTotal" in text or "isn't defined" in text else "fails"
    first = text.split("\n")[1] if text.startswith("asked the query's table") else text
    return "yes" if "has a result" in first else "undefined" if "unattainable" in first else "open" if "unanswered" in first else "no"


def tables(d: Path) -> None:
    print("## The first step that fails, and the steps that take longest (ms)")
    for r in load(d / "phases.jsonl.xz"):
        size = "10^30" if r["size"] == 10**30 else str(r["size"])
        search = [s for s in r["steps"] if s["step"][1] == " " and s["step"][0] in "12345678"]
        old = [s for s in r["steps"] if s["step"][:2] in ("9 ", "10")]
        table = [s for s in r["steps"] if s["step"][:2] in ("11", "12")]
        def first(ss: list[dict[str, Any]]) -> str:
            bad = [f"{s['step']}: {s['end']}" for s in ss if not s["ok"]]
            return bad[0] if bad else "-"
        done = [s["end"] for s in search if s["step"] == "8 kernel"]
        wrong = [s["end"] for s in search if s["step"] == "8 kernel, wrong evidence"]
        assert "ACCEPTED" not in wrong, r
        long = max(r["steps"], key=lambda s: s["us"], default=None)
        slow = f"{long['step']} {long['us'] / 1000:.0f}" if long else ""
        print(f"{r['group']} | {size} | search: {first(search)} | {done[0][:14] if done else '-'} | show: {first(old)} | {old[-1]['end'] if old else '-'} | find's table: {first(table)} | {table[-1]['end'] if table else '-'} | longest {slow} | {r['end']}, {r['MB']} MB")
    if not (d / "time.jsonl.xz").exists():
        return
    # The steps end as the whole commands do.
    ends = {(r["group"], r["term"], r["size"]): r["steps"][-1 if r["steps"][-1]["step"][:2] == "1 " else -3] for r in load(d / "phases.jsonl.xz") if not r["group"].endswith("the lemma")}
    whole = [answer(r["runs"][0]["said"]) for r in load(d / "time.jsonl.xz") if r["way"] == "show"]
    for (key, s), w in zip(ends.items(), whole, strict=True):
        assert s["ok"] == (not w.startswith("fail") and not (w == "refused")) and (s["ok"] is False or w in s["end"] or w == "undefined"), (key, s["end"], w)
    print("\n## Whole commands: median of five, ms (heartbeats)")
    rows = load(d / "time.jsonl.xz")
    for find, show in zip(rows[::2], rows[1::2], strict=True):
        assert (find["way"], show["way"]) == ("find", "show") and find["group"] == show["group"]
        group, size, ways = find["group"], find["size"], {"find": find, "show": show}
        cells = []
        for w, r in ways.items():
            if len(r["runs"]) < 5:
                cells.append(f"{w}: {r['end']} at {r['MB']} MB")
                continue
            said = {answer(x["said"]) for x in r["runs"]}
            assert len(said) == 1, r
            [a] = said
            assert a == r["right"] or a not in ("yes", "no") or not r["right"], f"wrong: {group} {size} {w}: {a}"
            cells.append(f"{w}: {a} {statistics.median(x['us'] for x in r['runs']) / 1000:.0f} ({statistics.median(x['beats'] for x in r['runs'])})")
        print(f"{group} | {'10^30' if size == 10**30 else size} | " + " | ".join(cells))


def main(args: list[str]) -> None:
    match args:
        case ["phases", out]:
            phases(Path(out))
        case ["time", out]:
            timed(Path(out))
        case ["tables", d]:
            tables(Path(d))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
