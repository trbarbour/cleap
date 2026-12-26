#!/usr/bin/env python3
"""Step CA20G: each transition of CA17B's and CA18F's compiled searches is computed once, and the old defect is seen when it
is put back (doc/reports/REPORT-CA20G.md). Run by hand; the study's check covers agda/clients/CA20G and
agda/test/refused/CA20G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20g/run.py check'      generated code, counts and allocation; against counts.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20g/run.py record'     the same, but write agda/ca20g/counts.txt

Three programs are built from copies: the sources as they are, and two in which the repair of one search is taken out. All
are step CA19K's client and use its driver, whose own check compares 33,101 sessions and keeps the new counts in
agda/ca20g/recorded.txt. Needs `agda` of the study's pin on the PATH. Nothing is timed.
"""
import re
import shutil
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
COUNTS: Final = HERE / "ca20g" / "counts.txt"
REPAIRED: Final = "= once lift ("
BROKEN: Final = "= lift ("


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20g: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
k: Final = landed("ca19k")


@dataclass(frozen=True)
class Version:
    name: str
    broken: str | None                                   # the module without its repair

    def factor(self, engine: str) -> int:
        """How often this search computes each transition. `l` is CA17B's, `c` is CA18F's."""
        return 3 if {"l": "CA17B", "c": "CA18F"}.get(engine) == self.broken is not None else 1


VERSIONS: Final = (Version("as it is", None), Version("CA17B's repair taken out", "CA17B"), Version("CA18F's repair taken out", "CA18F"))
SESSIONS: Final = ((k.Work("a", 4, 0, 0, 0), k.ALL, 5), (k.Work("a", 26, 20, 0, 25), 3, 7), (k.Work("d", 8, 0, 30, 3), 1, k.ALL))


def built(root: Path, version: Version) -> k.Programs:
    for part in ("src", "clients", "ca19k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    if version.broken:
        file = root / "clients" / version.broken / "Machine.agda"
        text = file.read_text()
        if text.count(REPAIRED) != 1:
            fail(f"{version.broken} has no repair to take out")
        file.write_text(text.replace(REPAIRED, BROKEN))
    return k.Programs(root).build("counting", "timed")


def written(programs: k.Programs, module: str) -> int:
    """How often the generated Haskell of that module's `step` has the inner transition."""
    text = (programs.root / "counting" / "MAlonzo" / "Code" / module / "Machine.hs").read_text()
    body = re.search(r"^du_step_\d+ v0\n(.*?)^(?:--|\S)", text, re.M | re.S)
    if not body:
        fail(f"{module}'s step isn't in the generated code")
    return len(re.findall(r"\.du_advance_\d+", body[1]))


def looked_at(version: Version, programs: k.Programs) -> list[str]:
    lines = [f"{version.name}:"]
    code = {engine: written(programs, module) for engine, module in (("l", "CA17B"), ("c", "CA18F"))}
    if code != {engine: version.factor(engine) for engine in "lc"}:
        fail(f"{version.name}: the generated code has the transition {code} times")
    lines.append(f"  in the generated step: CA17B {code['l']}, CA18F {code['c']}")
    # Right replies, whether broken or not: pauses at every microstep of the small trees, the transfer included.
    said, bad = k.wrong(programs)
    if bad:
        fail(f"{version.name}: {bad[0]}")
    lines.append(f"  {said[0]}")
    for w, wanted, q in SESSIONS:
        plan = k.until_end(w, wanted, q)
        spent = [r.spent for r in k.replies(w, plan)]
        once = sum(amount == 1 for amount in Counter(s.older for s in k.steps(w)).values())
        ticks, moves = dict[str, int](), dict[str, int]()
        for engine in "lcst":
            module, tick, inner = k.ENGINES[engine]
            if "".join(programs.ask([w.text(engine, "v", plan)], "counted")) != "".join(r.summary() for r in k.replies(w, plan)):
                fail(f"{version.name}, {w}: {engine} isn't answered as the account says")
            ticks[engine], moves[engine] = programs.entered("counted", module, tick), programs.entered("counted", inner, "advance")
        # The two mistakes are apart: a broken step has the right number of microsteps, and the client that asks
        # three times has too many of them with a repaired step as well.
        if any(ticks[e] != sum(spent) for e in "lcs") or ticks["t"] != 3 * sum(spent) - spent[-1]:
            fail(f"{version.name}, {w}: microsteps {ticks}")
        if any(moves[e] != version.factor(e) * once for e in "lcs") or moves["t"] <= version.factor("c") * once:
            fail(f"{version.name}, {w}: transitions {moves}; each search has {once} to do")
        lines.append(f"  {w.member} {w.p} {w.m} {w.h} {w.n}, {len(spent)} requests: {sum(spent)} microsteps, asked again {ticks['t']}; "
                     f"{once} transitions, computed: CA17B {moves['l']}, CA18F {moves['c']}, CA19K {moves['s']}, asked again {moves['t']}")
    # The program with Agda's usual flags. Its replies are compared by their checksum.
    for w in k.MAIN:
        mb = {engine: k.timed(programs, w, f"{engine}, 100 each").sample.allocated for engine in "lcs"}
        # The helper itself costs about 8 MB here, for a function and three fields that are taken later.
        if (mb["c"] - mb["s"] > 15) != (version.broken == "CA18F"):
            fail(f"{version.name}, {k.name(w)}: CA18F allocates {mb['c']:.0f} MB, and CA19K {mb['s']:.0f}")
        lines.append(f"  usual build, {k.name(w)}, 100 each, allocated MB: CA17B {mb['l']:.0f}, CA18F {mb['c']:.0f}, CA19K {mb['s']:.0f}")
    return lines


def main() -> None:
    if sys.argv[1:] not in (["check"], ["record"]):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as directory:
        roots = [Path(directory) / str(j) for j in range(len(VERSIONS))]
        with ThreadPoolExecutor(2) as pool:
            programs = list(pool.map(built, roots, VERSIONS))
        report = "\n".join(line for version, those in zip(VERSIONS, programs, strict=True) for line in looked_at(version, those)) + "\n"
    print(report, end="")
    if sys.argv[1] == "record":
        COUNTS.write_text(report)
    elif report != COUNTS.read_text():
        fail(f"this isn't what {COUNTS.name} says")


if __name__ == "__main__":
    main()
