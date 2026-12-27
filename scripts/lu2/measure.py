#!/usr/bin/env python3
"""Step LU2: `#logic_neg_show` by the orders of PROTOCOL.md, each request by all orders in one process.

    python3 scripts/lu2/measure.py weeks SCALE DIR      # the 26 weeks of step LU1, DIR/weeks-SCALE.jsonl
    python3 scripts/lu2/measure.py plans DIR            # `given` and `other` of its client, DIR/plans.jsonl
    python3 scripts/lu2/measure.py queries REPEAT DIR   # the requests of the checked-in files, DIR/queries-REPEAT.jsonl

First `lake build` here, and in the repository. Two Lean processes run at once.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lu1"))
import weeks as lu1  # noqa: E402

ORDERS = ("today", "first", "capped")
JOBS = 2
CLIENT = "import Command\nimport Cleap.Bridge.LU1Client\nopen Cleap.Bridge.LU1Client Cleap.Bridge.NegTable\n"


def timed(key: str, turn: int, show: str, within: str = "") -> str:
    """`show` by each order; `turn` says which one is first."""
    k = turn % len(ORDERS)
    return "".join(f'{within}lu2_time "{key}" "{o}" {show}\n' for o in ORDERS[k:] + ORDERS[:k])


def run(out: Path, name: str, texts: list[str]) -> None:
    def lean(i: int) -> str:
        path = out / f"{name}-{i}.lean"
        path.write_text(texts[i])
        r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
        assert r.returncode == 0, r.stdout[-3000:] + r.stderr[-3000:]
        return r.stdout

    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lean, range(len(texts))))
    rows: list[str] = []
    stages: list[str] = []
    for line in said.splitlines():
        kind, _, rest = line.partition("\t")
        if kind == "STAGES":
            stages = rest.split("\t")
        elif kind == "TIME":
            rows.append(json.dumps({**json.loads(rest), "by": stages[0] if stages else None, "stages": [int(x) for x in stages[1:]]}, ensure_ascii=False))
            stages = []
    (out / f"{name}.jsonl").write_text("\n".join(rows) + "\n")
    print(f"{name}: {len(rows)} runs")


def numbers(xs: tuple[int, ...]) -> str:
    return "⟨" + ", ".join(map(str, xs)) + "⟩"


def weeks(scale: int, out: Path) -> None:
    ws = [timed(w.name, i, f"#logic_neg_show ask {numbers(w.scaled(scale).hours)}") for i, w in enumerate(lu1.weeks())]
    run(out, f"weeks-{scale}", [CLIENT + "".join(ws[k::JOBS]) for k in range(JOBS)])


def plans(out: Path) -> None:
    base = numbers(lu1.BASE)
    good, bad = numbers((2, 0, 0, 1, 2, 0, 2, 2, 1, 0)), numbers((1, 0, 0, 1, 2, 0, 2, 2, 1, 0))
    asked = {"check good": f"check {base} {good}", "check bad": f"check {base} {bad}", "another": f"another {base} {good}"}
    run(out, "plans", [CLIENT + timed(k, i, f"#logic_neg_show {e}") for i, (k, e) in enumerate(asked.items())])


def queries(repeat: int, out: Path) -> None:
    text = (HERE.parent / "m33" / "Client.lean").read_text()
    imports = "\n".join(re.findall(r"^import (?!Request).*$", text, re.M))
    sections: list[str] = []
    turn = repeat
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
            sections[-1] += timed(f"{n} {m[3]} {m[4]}".replace("\\", "\\\\").replace('"', '\\"'), turn,
                                  f"#logic_neg_show {m[3]}.{reply} {m[4]} ⟨0, Cleap.Bridge.defaultSchedule, 2⟩", m[1] or "")
            turn += 1
    run(out, f"queries-{repeat}", [f"import Command\n{imports}\n" + "\n".join(sections[k::JOBS]) for k in range(JOBS)])


def main(args: list[str]) -> None:
    out = Path(args[-1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    match args[:-1]:
        case ["weeks", scale]:
            weeks(int(scale), out)
        case ["plans"]:
            plans(out)
        case ["queries", repeat]:
            queries(int(repeat), out)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
