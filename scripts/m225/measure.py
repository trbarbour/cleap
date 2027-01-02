#!/usr/bin/env python3
"""Step M225: step M219's generated queries, asked through `#logic_neg_find` and `#logic_neg_show`. PROTOCOL.md has the rules.

python3 scripts/m225/measure.py ask SEED COUNT DIR    # writes DIR/SEED.jsonl; first `lake build Cleap.Bridge.M225Graph Cleap.Bridge.AddRefRec`
python3 scripts/m225/measure.py judge FILE ...        # compares the recorded replies with the truth
"""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parents[1]
ROOT = SCRIPTS.parent


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M219 = load("m219_measure", SCRIPTS / "m219" / "measure.py")
GRAPH = "#m225_graph"
HEAD = """import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M225Graph
set_option linter.unusedVariables false
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
"""


def run(path: Path, groups: list[tuple[Any, list[Any]]]) -> list[dict[str, Any]]:
    """One file. Each command has a line of its own, by which its message is found."""
    lines, what = HEAD.splitlines(), dict[int, tuple[str, str]]()
    for q, rs in groups:

        def add(text: str, *tag: str) -> None:
            lines.append(text)
            what[len(lines)] = (tag[0], tag[1])

        x = q.name
        add(f"@[logic] def {x} : N := let n : N := free; let m : N := free; {M219.text(q.body)}", x, "definition")
        add(f"{GRAPH} {x} public n m", x, "graph")
        add(f"#logic_neg_table {x} rules [guardAtom, letFree, guardsClash, alternatives]", x, "table")
        for r in rs:
            n, m = r.inputs
            at = f"({x}.input {n} {m})"
            ask = f"{x}.replyAny (Request.any {at})" if r.value is None else f"{x}.reply (Request.value {at} (.ofNat {r.value}))"
            add(f"#logic_neg_find {f'(changing := {r.changing}) ' if r.changing else ''}{ask} ⟨0, defaultSchedule, 2⟩", r.key, "find")
            add(f"#logic_neg_show {ask} ⟨0, defaultSchedule, 2⟩", r.key, "show")
    path.write_text("\n".join(lines) + "\n")
    done = subprocess.run(["lake", "env", "lean", "--json", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    said = dict[int, list[Any]]()
    for message in map(json.loads, done.stdout.splitlines()):
        if message["severity"] != "warning":
            said.setdefault(message["pos"]["line"], []).append(message)
    out = []
    for spot, (key, kind) in what.items():
        ms = said.get(spot, [])
        assert kind == "definition" or len(ms) == 1, (path, spot, ms, done.stderr[-500:])
        out += [{"key": key, "what": kind, "error": x["severity"] == "error", "text": x["data"]} for x in ms]
    return out


def ask(seed: int, count: int, out: Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    todo = [(q, list(M219.requests(seed, q))) for q in M219.queries(seed, count)]
    with ThreadPoolExecutor(3) as pool:
        parts = list(pool.map(lambda i: run(out / f"part{seed}_{i}.lean", todo[i : i + 4]), range(0, len(todo), 4)))
    rows = [json.dumps({"seed": seed, "count": count}), *(json.dumps(r, ensure_ascii=False) for p in parts for r in p)]
    (out / f"{seed}.jsonl").write_text("\n".join(rows) + "\n")


def plain(said: str) -> str:
    """A reply of the table in the words that step M219's judge reads."""
    return said.removeprefix("certified: ")


def judge(paths: list[Path]) -> None:
    wrong = 0
    for path in paths:
        head, *rows = M219.records(path)
        seed = int(head["seed"])
        qs = {q.name: q for q in M219.queries(seed, int(head["count"]))}
        counts, errors = Counter[str](), list[str]()
        over = {r["key"] for r in rows if r["what"] == "graph" and "as it was written" in r["text"]}
        old = SCRIPTS / "m219" / "data" / f"{seed}.jsonl.xz"
        before = {str(r["key"]): str(r["text"]) for r in M219.records(old) if "key" in r} if old.exists() else {}
        for row in rows:
            if row["what"] not in ("find", "show"):
                errors += [f"{row['key']}, {row['what']}: {row['text'][:300]}"] if row["error"] else []
                continue
            r, text = M219.parse(row["key"], qs), plain(row["text"])
            kind = "stop" if row["error"] else M219.kind(text)
            size = "more than eight alternatives" if r.query.name in over else "at most eight"
            counts[f"{row['what']}, {size}: truth {'yes' if r.holds() else 'no'}, reply {kind}"] += 1
            if row["what"] == "find":
                if r.changing:
                    line = M219.line_of(text, r)
                    counts[
                        f"change, {size}: " + ("not read" if not line or "isn't read" in line else "undecided" if "undecided" in line else "no number helps" if "no number" in line else "a number")
                    ] += 1
                if size == "at most eight" and kind in ("open", "stop"):
                    print(f"  unanswered: {r.key}: {text.splitlines()[0][:150]}")
                if r.key in before and M219.kind(before[r.key]) != kind:
                    print(f"  step M219 said {M219.kind(before[r.key])}, now {kind}: {r.key}")
            for f in M219.faults(r, text if row["what"] == "find" else re.sub(r"\n.*", "", text)):
                # The table says nothing of a change.
                wrong += 1
                print(f"FAULT {row['what']} {r.key}: {f}")
        print(f"seed {seed}: {len(qs)} queries, {len(over)} of them with more than eight alternatives, {sum(r['what'] == 'find' for r in rows)} requests, {len(errors)} errors")
        for name, n in sorted(counts.items()):
            print(f"  {name}: {n}")
        for e in errors[:10]:
            print(f"  error {e}")
    print(f"FAULTS: {wrong}")
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["ask", seed, count, out]:
            ask(int(seed), int(count), Path(out).resolve())
        case ["judge", *files] if files:
            judge([Path(f) for f in files])
        case _:
            sys.exit(__doc__)
