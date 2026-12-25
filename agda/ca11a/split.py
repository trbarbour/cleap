#!/usr/bin/env python3
"""Step CA11A: the answer interface apart from the search, on copies (doc/reports/REPORT-CA11A.md). Run by hand; the study's
check covers agda/clients/CA11A and agda/test/refused/CA11A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py check'     what the client reaches, in its source and when
                                                                              generated, before and after proposed.patch, and two
                                                                              changes put in to see whether they are noticed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py link'      the client compiled with each provider, before and
                                                                              after: its answers, and what is linked; 5 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py link <raw.csv>'   the same, then seven samples of a request
                                                                              that needs all the evidence. Run nothing else then
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11a/split.py copy <directory>'   a new copy of agda/ with the patch, for
                                                                              the study's other scripts

The patch is in the study since step CA11J, so this runs at the commit before it, 3f7ca768 (doc/trace/CA11J.md). On a later
tree it stops and says that the patch doesn't fit. What `check` says of the source is a part of agda/scripts/check.sh now.

Needs `agda` of the study's pin and `patch` on the PATH. Nothing in the checkout is changed.
"""
import csv
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, NoReturn

STEP: Final = Path(__file__).resolve().parent
AGDA: Final = STEP.parent
CORE: Final = "{-# OPTIONS --safe --cubical-compatible #-}"
CLIENT: Final = "CA11A.Report"          # the client with its printing, and no provider
PROVIDERS: Final = ("Bare", "Source", "Left", "Both", "Stored")
# What the client may reach, apart from Agda's own modules. Anything else is reported with the way to it.
ALLOWED: Final = frozenset(("Kics.Base", "Kics.Bag", "Kics.Outcome", "Meaning.Demand", "CA9C.Lists", "CA10A.Answers",
                            "CA10A.Consumer", "CA10A.Scores", "CA11A.Consumer", CLIENT))

Graph = dict[str, list[str]]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11a: {message}")


def agda(folder: Path, *arguments: str) -> str:
    settings = {k: v for k, v in os.environ.items() if k not in ("AGDA_DIR", "AGDA_EXEC_OPTIONS")} | {"HOME": str(folder), "LANG": "C.UTF-8"}
    done = subprocess.run(["agda", *arguments], cwd=folder, env=settings, capture_output=True, text=True)
    if done.returncode != 0:
        raise RuntimeError(f"agda {' '.join(arguments)}: exit {done.returncode}: {(done.stdout + done.stderr)[-2500:]}")
    return done.stdout


def patched(root: Path) -> None:
    """Applies the proposal. `patch` must find each text exactly where it is looked for."""
    done = subprocess.run(["patch", "-p2", "--fuzz=0", "--no-backup-if-mismatch", "-i", str(STEP / "proposed.patch")], cwd=root, capture_output=True, text=True)
    if done.returncode != 0 or "offset" in done.stdout:
        fail(f"proposed.patch doesn't fit this tree: {done.stdout}{done.stderr}")


def copy(root: Path, patch: bool) -> Path:
    shutil.copytree(AGDA, root, ignore=shutil.ignore_patterns("_build", "__pycache__", "MAlonzo"))
    if patch:
        patched(root)
    return root


def source_graph(root: Path, module: str) -> Graph:
    """Which module imports which, by Agda's own account. Each of ours must have the core's options and no others."""
    agda(root, f"--dependency-graph={module}.dot", f"clients/{module.replace('.', '/')}.agda")
    text = (root / f"{module}.dot").read_text()
    names = dict(re.findall(r'^\s*(m\d+)\[label="([^"]*)"', text, re.M))
    graph: Graph = {name: [] for name in names.values()}
    for start, end in re.findall(r"(m\d+) -> (m\d+)", text):
        graph[names[start]].append(names[end])
    if module not in graph:
        fail(f"{module} isn't in its own graph")
    for name in graph:
        if not name.startswith("Agda."):
            file = next(f for part in ("src", "clients") if (f := root / part / f"{name.replace('.', '/')}.agda").exists())
            if re.findall(r"^.*OPTIONS.*$", file.read_text(), re.M) != [CORE]:
                fail(f"{name} has other options than the core's")
    return graph


def generated_graph(code: Path) -> Graph:
    """The same for the Haskell text that Agda has written, by its import lines."""
    graph: Graph = {}
    for file in code.rglob("*.hs"):
        graph[".".join(file.relative_to(code).with_suffix("").parts)] = re.findall(r"^import qualified MAlonzo\.Code\.(\S+)", file.read_text(), re.M)
    return graph


def ways(graph: Graph, start: str) -> dict[str, tuple[str, ...]]:
    """Every module reached from `start`, with a shortest way to it."""
    found: dict[str, tuple[str, ...]] = {start: (start,)}
    queue = [start]
    for name in queue:
        for after in graph.get(name, []):
            if after not in found:
                found[after] = (*found[name], after)
                queue.append(after)
    return found


def ours(names: dict[str, tuple[str, ...]]) -> dict[str, tuple[str, ...]]:
    return {name: way for name, way in names.items() if not name.startswith("Agda.")}


def reached(root: Path) -> dict[str, dict[str, tuple[str, ...]]]:
    """What the client reaches in its source, and in what is generated for it alone."""
    source = ours(ways(source_graph(root, CLIENT), CLIENT))
    agda(root, "--compile", "--no-main", "--ghc-dont-call-ghc", f"--compile-dir={root / 'alone'}", f"clients/{CLIENT.replace('.', '/')}.agda")
    generated = generated_graph(root / "alone" / "MAlonzo" / "Code")
    if CLIENT not in generated:
        fail("nothing was generated for the client")
    return {"source": source, "generated": ours(ways(generated, CLIENT))}


def outside(names: dict[str, tuple[str, ...]]) -> list[str]:
    return [" -> ".join(way) for name, way in sorted(names.items()) if name not in ALLOWED]


def check(tmp: Path) -> None:
    before, after = copy(tmp / "before", False), copy(tmp / "after", True)
    with ThreadPoolExecutor(2) as pool:
        old, new = pool.map(reached, (before, after))
    for kind in ("source", "generated"):
        print(f"{kind}, before: {len(old[kind])} modules of the project: {' '.join(sorted(old[kind]))}")
        print(f"{kind}, after: {len(new[kind])}: {' '.join(sorted(new[kind]))}")
        if not any(way.endswith(" -> Kics.Runtime") for way in outside(old[kind])):
            fail(f"{kind}: before the patch the search should be seen, and isn't; the test shows nothing")
        if ways_out := outside(new[kind]):
            fail(f"{kind}: after the patch the client reaches {'; '.join(ways_out)}")
    # The search imported from far below, where no line of the client changes. Agda accepts both of these. An import that
    # nothing uses is seen in the source alone, since Agda writes no import line for it.
    lists = after / "clients" / "CA9C" / "Lists.agda"
    clean = lists.read_text()
    line, unit = "open import Kics.Bag\n", "adding = monoid 0 _+_"
    if clean.count(line) != 1 or clean.count(unit) != 1:
        fail("no single place for the planted import")
    unused = clean.replace(line, line + "import Kics.Runtime\n")
    used = unused.replace(unit, "adding = monoid (Kics.Runtime.height (Kics.Runtime.ret tt)) _+_")     # it is 0
    for what, text, kinds in (("unused", unused, {"source"}), ("used", used, {"source", "generated"})):
        lists.write_text(text)
        planted = reached(after)
        for kind in ("source", "generated"):
            seen = outside(planted[kind])
            if any(way.endswith("CA9C.Lists -> Kics.Runtime") for way in seen) != (kind in kinds):
                fail(f"{kind}, planted import, {what}: {seen}")
            print(f"{kind}, planted import, {what}: {'noticed: ' + '; '.join(seen) if seen else 'not there'}")
    # The twin: another import that is allowed there.
    lists.write_text(clean.replace(line, line + "import Kics.Outcome\n"))
    twin = reached(after)
    if any(outside(names) for names in twin.values()):
        fail("an allowed import is refused")
    print("twin with an allowed import: accepted")


DRIVER: Final = """{{-# OPTIONS --cubical-compatible #-}}
module Main{0} where
open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA11A.{0} using (program)
{{-# FOREIGN GHC import qualified Data.Text.IO as T #-}}
postulate interact : (String → String) → IO ⊤
{{-# COMPILE GHC interact = T.interact #-}}
main : IO ⊤
main = interact program
"""


def programs(tmp: Path) -> dict[tuple[str, str], Path]:
    """The ten programs: the client with each provider, before the patch and after it."""
    roots = {"before": copy(tmp / "before", False), "after": copy(tmp / "after", True)}
    for root in roots.values():
        drivers = root / "drivers"
        drivers.mkdir()
        # The drivers postulate input and output, so this library file can't say --safe.
        (drivers / "drivers.agda-lib").write_text("name: ca11a\ninclude: . ../src ../clients\nflags: -W error\n")
        for name in PROVIDERS:
            (drivers / f"Main{name}.agda").write_text(DRIVER.format(name))

    def prepare(root: Path) -> None:        # one by one, since they share the interface files that they write
        for name in PROVIDERS:
            agda(root / "drivers", f"Main{name}.agda")

    def build(job: tuple[str, str]) -> Path:
        name, when = job
        out = roots[when] / f"out-{name}"
        agda(roots[when] / "drivers", "--compile", "--ghc-flag=-rtsopts", f"--compile-dir={out}", f"Main{name}.agda")
        return out / f"Main{name}"

    jobs = [(name, when) for name in PROVIDERS for when in roots]
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(prepare, roots.values()))
        return dict(zip(jobs, pool.map(build, jobs), strict=True))


def answer(program: Path, request: str, *options: str) -> str:
    return subprocess.run([program, *options], input=request + "\n", capture_output=True, text=True, timeout=120, check=True).stdout.strip()


def link(built: dict[tuple[str, str], Path]) -> None:
    lines = [line for line in (STEP / "expected.txt").read_text().splitlines() if not line.startswith("#")]
    print("provider | patch | modules of ours generated | of them linked | bytes of their Haskell | bytes of the program, stripped | Kics.Runtime linked | answers as expected")
    for (name, when), program in built.items():
        requests = [line.split(" => ") for line in lines if line.startswith(f"{name} ")]
        if not requests:
            fail(f"nothing to ask of {name}")
        for request, want in requests:
            if (got := answer(program, request.partition(" ")[2])) != want:
                fail(f"{when}, '{request}' prints '{got}'; expected '{want}'")
        code = program.parent / "MAlonzo" / "Code"
        written = [f for f in code.rglob("*.hs") if f.relative_to(code).parts[0] != "Agda"]
        if bad := [f for f in written if f.relative_to(code).parts[0] in ("Cubical", "Univalence")]:
            fail(f"{name}: a Cubical module is generated: {bad}")
        # GHC links what the program imports, so not every module that Agda has written.
        linked = ours(ways(generated_graph(code), f"Main{name}"))
        size = sum((code / f"{module.replace('.', '/')}.hs").stat().st_size for module in linked)
        bare = program.with_suffix(".stripped")
        subprocess.run(["strip", "-o", str(bare), str(program)], check=True)
        print(f"{name} | {when} | {len(written)} | {len(linked)} | {size} | {bare.stat().st_size} | "
              f"{'yes' if 'Kics.Runtime' in linked else 'no'} | {len(requests)}")


SAMPLES: Final = 7
N: Final = 60       # up-to N, asked with fuel enough: N + 1 answers, each looked up in the other provider's list


def measure(built: dict[tuple[str, str], Path], raw: Path) -> None:
    """The same request to each of the providers that search, before and after: one round unrecorded, then seven, interleaved."""
    chosen = {job: program for job, program in built.items() if job[0] in ("Left", "Both", "Stored")}
    down, up = [" ".join(map(str, r)) for r in (range(N, -1, -1), range(N + 1))]
    total = N * (N + 1) // 2
    want = {name: f"exhausted {down} ; exhausted {second} ; at {places} ; total {total} ; absent ; absent"
            for name, second, places in (("Left", down, up), ("Both", up, down), ("Stored", down, up))}
    request = f"0 {N} {N} {N} {N + 1} 0"
    fields = ("mut_cpu_seconds", "GC_cpu_seconds", "total_wall_seconds", "bytes allocated", "max_bytes_used")
    rows: list[tuple[str, str, int, float, float, float, float]] = []
    for sample in range(SAMPLES + 1):
        for (name, when), program in chosen.items():
            note = program.with_suffix(".rts")
            if (got := answer(program, request, "+RTS", f"-t{note}", "--machine-readable", "-RTS")) != want[name]:
                fail(f"{when}, {name}: '{request}' prints '{got[:300]}'")
            seen = dict(re.findall(r'\("([^"]+)", "([^"]+)"\)', note.read_text()))
            mutator, collector, wall, allocated, live = (float(seen[field]) for field in fields)
            if sample:
                rows.append((name, when, sample, mutator + collector, wall, allocated, live))
    header = ("cpu_seconds", "elapsed_seconds", "bytes_allocated", "max_live_bytes")
    with raw.open("w", newline="") as file:
        csv.writer(file, lineterminator="\n").writerows([("provider", "patch", "sample", *header), *rows])
    for name, when in chosen:
        mine = [row[3:] for row in rows if row[:2] == (name, when)]
        print(f"{name}, {when}: " + "; ".join(f"{label} {statistics.median(column):.6g} ({min(column):.6g} to {max(column):.6g})"
                                                 for label, column in zip(header, zip(*mine, strict=True), strict=True)))


def main() -> None:
    match sys.argv[1:]:
        case ["copy", folder]:
            copy(Path(folder).resolve(), True)
        case ["check"]:
            with tempfile.TemporaryDirectory() as name:
                check(Path(name))
        case ["link", *raw] if len(raw) < 2:
            with tempfile.TemporaryDirectory() as name:
                built = programs(Path(name))
                link(built)
                for file in raw:
                    measure(built, Path(file).resolve())
        case _:
            fail("give `check`, `link [<raw.csv>]` or `copy <new directory>`")


if __name__ == "__main__":
    main()
