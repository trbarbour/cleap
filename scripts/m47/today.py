#!/usr/bin/env python3
"""Step M47: `Today.lean`, the text of `#logic_neg_show` with a clock.

    today.py [--check]

The elaborator is taken from `Cleap/Bridge/NegTableGen.lean` as it stands, under the name `m47_today`, with five insertions: the clock is read before the
reply is read, after it, and before the message; and the kernel's checks are counted by a copy of `kernelDecides`. Nothing else differs."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent.parent / "Cleap" / "Bridge" / "NegTableGen.lean"


def between(text: str, start: str, end: str) -> str:
    assert text.count(start) == 1, start
    i = text.index(start)
    return text[i:text.index(end, i)]


def put(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1, old
    return text.replace(old, new)


def written() -> str:
    source = SOURCE.read_text()
    kernel = between(source, "def kernelDecides", "\nopen Cleap.Bridge.AbsCases")
    kernel = put(kernel, "def kernelDecides", "def timedDecides")
    kernel = put(kernel, "        addDecl (.thmDecl { name := `_kernelDecides, levelParams := [], type := ty, value := v })\n",
                 "        let t0 ← IO.monoNanosNow\n"
                 "        try addDecl (.thmDecl { name := `_kernelDecides, levelParams := [], type := ty, value := v })\n"
                 "        finally let t1 ← IO.monoNanosNow; spent.modify fun s => { s with kernel := s.kernel + (t1 - t0) / 1000, checks := s.checks + 1 }\n")
    show = between(source, "@[command_elab logicNegShow]", "/-! ## A5.1")
    show = put(show, "@[command_elab logicNegShow] def elabLogicNegShow", "@[command_elab m47Today] def elabToday")
    show = show.replace("kernelDecides", "timedDecides")
    show = put(show, "    let (j?, names?,", "    spent.set {}\n    let t0 ← IO.monoNanosNow\n    let (j?, names?,")
    show = put(show, "    let some j := j?", "    let t1 ← IO.monoNanosNow\n    let some j := j?")
    show = put(show, "    logInfo m!\"{txt}{reasonTxt}", "    let t2 ← IO.monoNanosNow\n    spent.modify fun s => { s with read := (t1 - t0) / 1000, confirm := (t2 - t1) / 1000 }\n    logInfo m!\"{txt}{reasonTxt}")
    return f"""import Cleap.Bridge.NegTableGen

/-! `#logic_neg_show` with a clock (step M47). **Written by `today.py`, not edited by hand.** -/

namespace Cleap.Bridge.NegTableGen
open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenDefT addGenClaim atomically)

/-- Microseconds: reading the reply; everything after it; and of that the kernel, with how many checks it made. -/
structure Spent where
  read : Nat := 0
  confirm : Nat := 0
  kernel : Nat := 0
  checks : Nat := 0
  deriving Inhabited

initialize spent : IO.Ref Spent ← IO.mkRef {{}}

syntax (name := m47Today) "m47_today " term : command

{kernel}
{show}
end Cleap.Bridge.NegTableGen
"""


def main() -> None:
    target, text = HERE / "Today.lean", written()
    if "--check" in sys.argv:
        assert target.read_text() == text, "Today.lean isn't what the source says"
    else:
        target.write_text(text)


if __name__ == "__main__":
    main()
