#!/usr/bin/env python3
"""Step LU1: small changes of one week, asked of today's command and of step M30's finder, beside an enumeration.

    python3 scripts/lu1/weeks.py command 1    # `#logic_neg_show`, with the hours of `base`
    python3 scripts/lu1/weeks.py command 4    # the same with every number four times as large
    python3 scripts/lu1/weeks.py finder       # `M30Bound.find`, at five scales

First `lake build Cleap.Bridge.LU1Client Cleap.Bridge.M30Bound`. Four Lean processes run at once. The files are written to a temporary directory.
"""

from __future__ import annotations

import itertools
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

DAYS = ("Mon", "Tue", "Wed", "Thu", "Fri")
NAMES = ("need", "adaWeek", "benWeek", *(f"ada{d}" for d in DAYS), *(f"ben{d}" for d in DAYS))
BASE = (2, 5, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0)
JOBS = 4
CLOCK = '#eval (do IO.println s!"T {← IO.monoMsNow}" : IO Unit)\n'


@dataclass(frozen=True)
class Week:
    name: str
    hours: tuple[int, ...]

    def scaled(self, m: int) -> Week:
        return Week(self.name, tuple(m * x for x in self.hours))


def weeks() -> list[Week]:
    """`base`, each number one less and one more where that is no less than 0, and Ben away on Tuesday."""
    out = [Week("base", BASE)]
    for i, step in itertools.product(range(len(BASE)), (-1, 1)):
        if BASE[i] + step >= 0:
            out.append(Week(f"{NAMES[i]}{step:+d}", (*BASE[:i], BASE[i] + step, *BASE[i + 1:])))
    away = NAMES.index("benTue")
    return [*out, Week("benTue=0", (*BASE[:away], 0, *BASE[away + 1:]))]


def possible(w: Week) -> bool:
    """Tries every choice of Ada's hours. Ben then does the rest, since more hours for him never help."""
    need, ada_week, ben_week = w.hours[:3]
    ada, ben = w.hours[3:8], w.hours[8:]
    for xs in itertools.product(*(range(h + 1) for h in ada)):
        rest = [max(0, need - x) for x in xs]
        if sum(xs) <= ada_week and sum(rest) <= ben_week and all(r <= h for r, h in zip(rest, ben)):
            return True
    return False


def lean(directory: Path, name: str, text: str) -> str:
    path = directory / f"{name}.lean"
    path.write_text(text)
    return subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True, check=False).stdout


def command(scale: int) -> None:
    ws = [w.scaled(scale) for w in weeks()]

    def text(some: list[Week]) -> str:
        head = "import Cleap.Bridge.LU1Client\nopen Cleap.Bridge.LU1Client Cleap.Bridge.NegTable\n"
        asked = (f'#print "W {w.name}"\n{CLOCK}#logic_neg_show ask ⟨{", ".join(map(str, w.hours))}⟩\n{CLOCK}' for w in some)
        return head + "".join(asked)

    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda k: lean(Path(tmp), f"Command{k}", text(ws[k::JOBS])), range(JOBS)))
    rows: list[tuple[int, str, str, bool]] = []
    truth = {w.name: possible(w) for w in ws}
    for m in re.finditer(r"W (\S+)\nT (\d+)\n(.*?)T (\d+)\n", said, re.DOTALL):
        verdict = re.search(r"has a result|certified: no result|unanswered|timeout", m[3])
        assert verdict is not None, m[3]
        rows.append((int(m[4]) - int(m[2]), m[1], verdict[0], truth[m[1]]))
    assert len(rows) == len(ws), f"{len(rows)} replies to {len(ws)} requests"
    for ms, name, verdict_, true in sorted(rows):
        print(f"{ms:6d} ms  {name:10s} {verdict_:20s} {'a plan exists' if true else 'no plan exists'}")
    answered = [r for r in rows if r[2] in ("has a result", "certified: no result")]
    wrong = [r for r in answered if (r[2] == "has a result") != r[3]]
    print(f"scale {scale}: {len(answered)} of {len(rows)} answered, {len(wrong)} wrong")


def guards(w: Week) -> str:
    """The guards of `week` in their order, as rows `Σ c · x + k ≤ 0`, over the unknowns with the innermost first."""
    h = dict(zip(NAMES, w.hours))
    unknowns = [f"{who}{d}" for who in ("a", "b") for d in DAYS][::-1]
    rows: list[tuple[dict[str, int], int]] = []
    for d in DAYS:
        rows += [({f"a{d}": 1}, -h[f"ada{d}"]), ({f"b{d}": 1}, -h[f"ben{d}"]), ({f"a{d}": -1, f"b{d}": -1}, h["need"])]
    rows += [({f"a{d}": 1 for d in DAYS}, -h["adaWeek"]), ({f"b{d}": 1 for d in DAYS}, -h["benWeek"])]
    return "[" + ", ".join(f"⟨{i}, [{', '.join(str(c.get(x, 0)) for x in unknowns)}], {k}⟩" for i, (c, k) in enumerate(rows, 1)) + "]"


FINDER = """import Cleap.Bridge.M30Bound
open Cleap.Bridge
def named (D : M23Round.Derivation) : List Nat :=
  let parts (l : M23Round.Line) : List (Int × M23Round.Src) := match l.how with | .sum ps => ps | .div .. => []
  ((D.lines.flatMap parts).filterMap fun (p : Int × M23Round.Src) => match p.2 with | .row i => some i | _ => none).mergeSort (fun a b => decide (a ≤ b))
def say (name : String) (want : Bool) (gs : List LeastPoint.Con) : IO Unit := do
  let start ← IO.monoNanosNow
  let (r, _) := M30Bound.find {} 10 gs
  let (right, text) := match r with
    | .excluded D _ => (!want, s!"no plan, by guards {named D}")
    | .point y _ _ => (want, s!"plan {y}")
    | .stopped _ => (false, "stopped")
  IO.println s!"{if right then "right" else "WRONG"} {name} {text}"
  IO.println s!"{((← IO.monoNanosNow) - start) / 1000} us"
#eval show IO Unit from do
"""


def finder() -> None:
    # At 60 there are too many plans to try, and the week itself is tried. The guards form a network, so if fractions solve them, whole numbers do.
    # So a multiple of a week has a plan exactly when the week has one.
    text = FINDER
    for scale in (1, 2, 4, 8, 60):
        for w in weeks():
            big = w.scaled(scale)
            text += f'  say "{w.name} x{scale}" {str(possible(big if scale <= 8 else w)).lower()} {guards(big)}\n'
    with tempfile.TemporaryDirectory() as tmp:
        said = lean(Path(tmp), "Finder", text)
    print(said)
    times = sorted(int(t) for t in re.findall(r"^(\d+) us$", said, re.MULTILINE))
    print(f"{said.count('right ')} right, {said.count('WRONG ')} wrong; median {times[len(times) // 2]} us, most {times[-1]} us")


def main(args: list[str]) -> None:
    match args:
        case ["command", scale]:
            command(int(scale))
        case ["finder"]:
            finder()
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
