"""Step M26: the lines of a run and of `answers.tsv`, as types."""
import ast
import importlib.util
import sys
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "answers.tsv"
WORK = 100000
Row = tuple[list[int], int]


class Entry(NamedTuple):
    """One request of set E for any value. `side`: of the box with the point; for a miss or a stop, of the last box that was cleared."""
    system: str
    before: str
    reply: str
    side: str
    numbers: list[int] | None
    work: int
    output: int | None
    replay: str

    def line(self) -> str:
        return "\t".join([self.system, "any", self.before, self.reply, self.side, str(self.numbers or "-"), str(self.work),
                          "-" if self.output is None else str(self.output), self.replay])


class Line(NamedTuple):
    entry: Entry
    micros: int
    unknowns: int
    guards: list[Row]


def optional[T](read: Callable[[str], T], text: str) -> T | None:
    return None if text == "-" else read(text)


def numbers(text: str) -> list[int]:
    xs = ast.literal_eval(text)
    assert isinstance(xs, list) and all(type(x) is int and x >= 0 for x in xs), text
    return xs


def module(path: Path) -> ModuleType:
    """The script of another step, under a name of its own."""
    name = f"{path.parent.name}_{path.stem}"
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, path)
        assert spec is not None and spec.loader is not None
        sys.modules[name] = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sys.modules[name])
    return sys.modules[name]


def index(e: Entry) -> int:
    return int(e.system.removeprefix("E:"))


def unique(es: list[Entry]) -> None:
    assert len({e.system for e in es}) == len(es), "a request occurs twice"


def seek(where: Path) -> list[Line]:
    """DIR/seek, in the order of the systems. A point that Lean's check refused is an error here."""
    out = []
    for text in (where / "seek").open():
        f = text.rstrip("\n").split("\t")
        point, output = optional(numbers, f[4]), optional(int, f[6])
        assert (f[2] == "found") == (point is not None) == (output is not None), text
        out.append(Line(Entry(f[0], f[1], f[2], f[3], point, int(f[5]), output, "-" if point is None else "kernel"),
                        int(f[7]), int(f[8]), ast.literal_eval(f[9])))
    out.sort(key=lambda x: index(x.entry))
    unique([x.entry for x in out])
    return out


def frozen() -> list[Entry]:
    out = []
    for text in MANIFEST.open():
        f = text.rstrip("\n").split("\t")
        assert len(f) == 9 and f[1] == "any", text
        out.append(Entry(f[0], f[2], f[3], f[4], optional(numbers, f[5]), int(f[6]), optional(int, f[7]), f[8]))
    unique(out)
    return out


def requested() -> dict[str, str]:
    """The requests of set E in step M17's record, with its outcomes."""
    out: dict[str, str] = {}
    for text in (HERE / "../m17/outcomes.tsv").open():
        name, value, outcome, _ = text.rstrip("\n").split("\t")
        if name.startswith("E:"):
            assert value == "any" and name not in out, text
            out[name] = outcome
    return out
