#!/usr/bin/env python3
"""Step M55: both kinds of evidence for one system, as Lean files for the kernel.

    kernel.py DIR SET NAME PLACE DIVISOR  writes DIR/cases.lean, DIR/shared.lean and DIR/none.lean, from the run in DIR/SET.out

`lake lean` on each of them gives the time. `none.lean` has the needs and no evidence, so its time is to be taken off."""
import re
import sys
from pathlib import Path

HEAD = """import Cleap.Bridge.M55Shared
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Src Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (Parts)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy hiding Reply Stop
open Cleap.Bridge.M55Shared
set_option maxRecDepth 100000
def rows : List Row := {rows}
def qs : List Need := match takeOut {d} {n} {i} rows with | .ok p => needs {d} p | .error _ => []
"""


def row(text: str) -> str:
    cs, k = text.split(":")
    return f"([{cs}], {k})"


def src(text: str) -> str:
    return f".{ {'r': 'row', 'l': 'line', 'u': 'unknown'}[text[0]] } {text[1:]}"


def derivation(text: str) -> str:
    *lines, last = text.split(";")
    out = []
    for line in lines:
        how, says = line.split("=")
        if m := re.fullmatch(r"/(\d+)([rlu]\d+)", how):
            rule = f".div {m[1]} ({src(m[2])})"
        else:
            rule = f".sum [{', '.join(f'({m}, {src(s)})' for m, s in re.findall(r'([0-9]+)([rlu][0-9]+)', how))}]"
        out.append(f"⟨{rule}, {row(says)}⟩")
    return f"⟨[{', '.join(out)}], {src(last[1:])}⟩"


def main() -> None:
    out, name, i, d = Path(sys.argv[1]), sys.argv[3], sys.argv[4], sys.argv[5]
    _, n, guards = next(s for s in (out / f"{sys.argv[2]}.in").read_text().splitlines() if s.split("\t")[0] == name).split("\t")
    run = next(s.split("\t") for s in (out / f"{sys.argv[2]}.out").read_text().splitlines() if s.split("\t")[:3] == [name, i, d])
    assert (run[3], run[9]) == ("excluded", "shared")
    head = HEAD.format(rows=f"[{', '.join(map(row, guards.split(';')))}]", d=d, n=n, i=i)
    entries = [e.split("@") for e in run[4].split(" ")]
    listed = ",\n  ".join(f"⟨[{c}], {derivation(t)}⟩" for c, t in entries)
    (out / "none.lean").write_text(head)
    (out / "cases.lean").write_text(f"{head}def es : List Entry := [\n  {listed}]\ntheorem ok : check {d} {int(n) - 1} qs es = none := by decide +kernel\n")
    (out / "shared.lean").write_text(f"{head}theorem ok : shared {d} {int(n) - 1} qs {derivation(run[10])} = true := by decide +kernel\n")


if __name__ == "__main__":
    main()
