#!/usr/bin/env python3
"""Step M84: how often one turn of a function that Lean emitted runs `solve`, or goes through the points, on every path through its C code.

    emitted.py ROOT

ROOT is the checkout, after `lake build`. The reader is step M75's (`scripts/m75/emitted.py`). A function that calls itself is read for one turn: its own calls count as 0, except where they
are the question. A lazy trial is a function of its own in the C code, so each one is read apart."""
import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m75emitted", HERE.parent / "m75" / "emitted.py")
assert spec and spec.loader
m75: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m75)

MODULES = ["M7Least", "M8Diff", "M8Split", "M10Edges", "M11Edges", "M11Trial", "M9Cases", "M84Once"]
POINT = "LeastPoint_"
# What is counted, and in which functions. A module's name in front is that of step M84.
QUESTIONS: list[tuple[str, str, list[str]]] = [
    ("runs of `solve` for one node", "LeastPoint_solve", ["LeastPoint_look", "LeastPoint_Step_next", "LeastPoint_rows", "M84Once_node", "M84Once_rowsOnce"]),
    ("the edges of one node", "LeastPoint_edgesAt", ["LeastPoint_Step_next", "LeastPoint_rows", "M84Once_rowsOnce"]),
    ("passes that only listen", "LeastPoint_leftOpen", ["LeastPoint_searchWith", "LeastPoint_searchMore", "LeastPoint_trialEach", "LeastPoint_trialWithin", "M84Once_searchOnce"]),
    ("whole searches", "LeastPoint_searchFrom", ["LeastPoint_refute_x3f", "LeastPoint_settled", "M84Once_refuteOnce", "M84Once_verdict"]),
    ("whole searches of step M84", "M84Once_searchFromOnce", ["M84Once_refuteOnce", "M84Once_verdict"]),
    ("next turns of `coversFrom`", "LeastPoint_coversFrom", ["LeastPoint_coversFrom"]),
    ("tests by `coversFrom` in one turn", "LeastPoint_least", ["LeastPoint_coversFrom"])]


class Turn(m75.Counter):  # type: ignore[misc]
    def __init__(self, code: str, target: str) -> None:
        super().__init__(code)
        self.target = target
        self.known = {target: frozenset({1})}
        # A tail call of a function to itself is a jump to its start.
        for name, body in self.bodies.items():
            self.bodies[name] = body.replace("goto _start;", f"return {name}();" if name == target else "return 0;")

    def reaches(self, name: str, seen: "set[str] | None" = None) -> bool:
        m75.TARGET = self.target
        return bool(super().reaches(name, seen))

    def runs(self, name: str) -> frozenset[int]:
        # A function on the way to itself: the next turn isn't part of this one.
        return frozenset({0}) if name in self.open and name != self.target else super().runs(name)

    def turn(self, name: str) -> frozenset[int]:
        self.open.append(name)
        found = frozenset(self.walk(m75.Reader(self.bodies[name]).block(), [], ()))
        self.open.pop()
        return found


def main() -> None:
    build = Path(sys.argv[1]) / ".lake/build/ir/Cleap/Bridge"
    code = "\n".join((build / f"{m}.c").read_text() for m in MODULES)
    for question, target, names in QUESTIONS:
        print(f"{question}:")
        for name in names:
            counter = Turn(code, f"lp_KicsLean_Cleap_Bridge_{target}")
            full = f"lp_KicsLean_Cleap_Bridge_{name}"
            assert full in counter.bodies, name
            print(f"  {name}: {' or '.join(map(str, sorted(counter.turn(full))))}")


if __name__ == "__main__":
    main()
