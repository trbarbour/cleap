#!/usr/bin/env python3
"""Step CA30L: a desk of many saved searches that keeps the sums of what it owes, compiled (doc/trace/CA30L.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30l/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30l/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

What a command does is modelled as in ca29k/run.py, from which the callers and the builds are taken too. The sums are computed here for
each desk from all its searches.

1. Random callers with several searches, all pairs of stores, and rooms from none to more than enough: the client prints what is expected,
   and so does CA29K's desk, asked by the same program. The sums that it keeps are those of a scan, after each command and after each last
   frame. The desks that are wrong on purpose send more than the room, or something else than the right one.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser: how often the part of one search is worked out, and apart from that the steps from one
   open search to the next when a name is looked for. Both are just what is expected, for one search and for many.
4. The transitions, the replays at the end included, are the two sums that are printed.
5. Time, allocation and live data beside CA29K's desk, for 1 to 300 open searches. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca29k", HERE / "ca29k" / "run.py")
assert spec and spec.loader
k = importlib.util.module_from_spec(spec)
sys.modules["ca29k"] = k
spec.loader.exec_module(k)          # the desk that scans
b, i, v, m = k.b, k.i, k.v, k.m
Open, Tell, Text, Close, Limits = k.Open, k.Tell, k.Text, k.Close, k.Limits
PAIRS: Final = k.PAIRS
BARE, PEOPLE, SUMS, BEFORE, UNNOTICED, UNRETURNED = "bsaogu"
HUGE: Final = k.HUGE


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30l: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Work:
    """Of the accounting alone: parts worked out, and searches passed when a name is looked for."""
    parts: int = 0
    steps: int = 0

    def __add__(self, other: "Work") -> "Work":
        return Work(self.parts + other.parts, self.steps + other.steps)


@dataclass
class Books:
    output: str
    sums: list[tuple[int, int]]
    kept: Work          # by the desk that keeps its sums
    scanned: Work       # by the one that doesn't


def scan(desk: "k.Desk") -> tuple[int, int]:            # type: ignore[name-defined]
    return k.owed(desk), sum(s.aside for _, s in desk.table)


def steps(desk: "k.Desk", name: int) -> int:            # type: ignore[name-defined]
    """The newest search stands first, and a name that nobody has is looked for up to the end."""
    names = [n for n, _ in reversed(desk.table)]
    return names.index(name) + 1 if name in names else len(names) + 1


def books(limits: "k.Limits", commands: list["i.Command"]) -> Books:            # type: ignore[name-defined]
    desk, room = k.Desk(limits.credit, limits.allowance, limits.symbols, limits.slots), limits.room
    done = Books("", [], Work(), Work())
    if room < max(len(k.NO_MORE), len(k.FULL)):
        done.output = k.NOTICE if room >= len(k.NOTICE) else ""
        return done
    ending = None
    for at, c in enumerate(commands):
        if at == limits.most:
            ending = k.NO_MORE
            break
        done.scanned += Work(len(desk.table), 0)
        if room < len(k.NOTICE) + k.owed(desk):
            ending = k.FULL
            break
        s = k.one(c, desk)
        done.scanned += Work(len(s.desk.table), 0)
        if isinstance(c, Tell | Close):
            here = desk.find(c.place) is not None
            done.kept += Work(here * (2 if isinstance(c, Tell) else 1), steps(desk, c.place) + (steps(s.desk, c.place) if isinstance(c, Tell) else 0))
        elif isinstance(c, Open) and len(s.desk.table) > len(desk.table):
            done.kept += Work(1, 1)
        fits = room >= len(s.word.frame) + k.owed(s.desk)
        frame = s.word.frame if fits else k.NOTICE
        done.output += frame
        room -= len(frame)
        undone = not fits and (isinstance(c, Open) or isinstance(c, Tell) and c.event[0] == "p")
        desk = replace(desk, left=desk.left - s.new, symbols=desk.symbols - s.read) if undone else s.desk
        done.sums.append(scan(desk))
    if ending is not None:
        done.output += ending
        left = list(reversed(desk.table))
        for at in range(len(left) + 1):
            rest = scan(replace(desk, table=tuple(left[at:])))
            done.sums.append((rest[0] - 3, rest[1]))
        for name, s in left:
            then = k.replay(s, s.missing)[0] if s.missing and not s.refused else s
            done.output += k.last_frame(name, then).frame
    return done


# 1 ------------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 220


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(32)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, wrong = list[tuple[str, str]](), {UNNOTICED: list[tuple[str, int]](), UNRETURNED: list[tuple[str, str]]()}
    seen = dict.fromkeys(("page withheld", "opening withheld", "text refused", "unfunded", "no slot", "closed", "nobody", "suspended", "wrong number", "out of room", "out of commands"), 0)
    sums = 0
    for n in range(CALLERS):
        commands = (i.caller if n % 3 == 0 else k.busy)(rng, searches, PAIRS[n % 4])
        free = k.expected(Limits(), commands)
        opened = sum(int(line.split()[2]) for line in free.lines if line.startswith("opened"))
        for limits in (Limits(most=rng.randrange(len(commands) + 2)), Limits(rng.randrange(opened + 200), rng.randrange(free.new + 1), slots=rng.randrange(1, 4), most=rng.choice((99, rng.randrange(len(commands) + 1)))),
                       Limits(opened + rng.randrange(60), symbols=rng.randrange(free.read + 1))):
            need = len(k.expected(limits, commands).output)
            for room in {rng.randrange(need + 1), rng.randrange(need // 2, need + 1), max(need - 1, 0), need}:
                full = replace(limits, room=room)
                told, now = k.expected(full, commands), books(full, commands)
                if told.output != now.output:
                    fail(f"the models differ: {told.output}, {now.output}")
                work += [(k.request(BARE, full, commands), told.output), (k.request(PEOPLE, full, commands), told.people), (k.request(BEFORE, full, commands), told.output),
                         (k.request(SUMS, full, commands), "".join(f"{f} {a}\n" for f, a in now.sums))]
                sums += len(now.sums)
                for what, here in (("page withheld", told.lost), ("opening withheld", told.undone), ("text refused", "malformed" in told.people or "damaged" in told.people), *((x, x in told.people) for x in list(seen)[3:])):
                    seen[what] += bool(here)
                if room >= 3:
                    wrong[UNNOTICED].append((k.request(UNNOTICED, full, commands), room))
                    wrong[UNRETURNED].append((k.request(UNRETURNED, full, commands), told.output))

    def compare(item: tuple[str, str]) -> None:
        asked, want = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
        over = sum(pool.map(lambda x: len(v.ran(program, [x[0]])) > x[1], wrong[UNNOTICED]))
        other = sum(pool.map(lambda x: v.ran(program, [x[0]]) != x[1], wrong[UNRETURNED]))
    if min(seen.values()) < 50 or min(over, other) < 5:
        fail(f"the callers hardly reach some case: {seen}, {over}, {other}")
    print(f"callers: {len(work)} runs printed what is expected, of {CALLERS} callers, and {sums} pairs of sums were those of a scan; runs that show each case: {seen}")
    print(f"the wrong desks: more than the room was sent in {over} of {len(wrong[UNNOTICED])} runs if growth isn't noticed, and something else was sent in {other} if the old sums don't come back")


# 3 and 4 ------------------------------------------------------------------------------------------------------------------------

def entered(program: Path, asked: str) -> tuple[str, Callable[[str, str], int]]:
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=asked + "\n", cwd=program.parent, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"'{asked[:80]}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()

    def count(name: str, module: str) -> int:
        code = name.replace("-", "'45'")
        found = [re.match(rf"\s*(du?)_{code}_\d+\s+MAlonzo\.Code\.{module}\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
        by = {kind: sum(int(x[3]) for x in found if x and x[1] == kind) for kind in ("d", "du")}
        return by["du"] or by["d"]                      # d_ only calls du_, where there are both
    return done.stdout, count


def turning(of: "i.Search", open_: int, turns: int, pair: tuple[str, str], number: int) -> list["i.Command"]:        # type: ignore[name-defined]
    """Many searches at a number, and then a page of one transition of each in turn."""
    return [c for n in range(open_) for c in (Open(of, of.text(number), store=pair[n % 2]), Tell(n, f"w{number}"))] + [Tell(n % open_, "p1,1") for n in range(turns)]


def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    print("open searches, and commands | desk | parts worked out | steps from search to search for these | the same for the commands | transitions that GHC counted")
    for open_ in (1, 4, 16):
        asked = [*turning(of, open_, 32, ("l", "c"), 20), Tell(0, "c"), Tell(99, "p1,1"), Open(of, "7.", store="l"), Close(0), Text(0), Text(0)]
        limits = Limits(most=len(asked) - 1)
        told, now = k.expected(limits, asked), books(limits, asked)
        results = {}
        for desk, way, want in (("CA29K", BEFORE, now.scanned), ("sums kept", BARE, now.kept)):
            text, count = entered(program, k.request(way, limits, asked))
            parts, at, look = count("for-one", r"CA29K\.Room"), count("at", r"CA26Q\.Desk"), count("look-up", r"CA26Q\.Desk")
            made = b.profiled(program, k.request(way, limits, asked))[1] - told.requests
            results[desk] = (parts, at + look, made)
            if text != told.output or parts != want.parts or made != told.replayed + told.new:
                fail(f"{open_} open, {desk}: {parts} parts, {at} and {look} steps, {made} transitions; expected {want}, {told.replayed + told.new}")
        inner = results["CA29K"][1]
        extra_steps = results["sums kept"][1] - inner
        if extra_steps != now.kept.steps:
            fail(f"{open_} open: {extra_steps} more steps; expected {now.kept.steps}")
        for desk, (parts, _, made) in results.items():
            print(f"{open_}, {len(asked) - 1} | {desk} | {parts} | {extra_steps if desk != 'CA29K' else 0} | {inner} | {made}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = b.FREQUENT                        # every collection sees all live data; not timed
SELDOM: Final = ("-G1", "-A4m", "-F0.1")            # for runs that allocate over 1 GB, which would take minutes otherwise
DESKS: Final = {"CA29K": BEFORE, "sums kept": BARE}
NUMBER: Final = 100


def loads(of: "i.Search", store: str) -> dict[str, list["i.Command"]]:      # type: ignore[name-defined]
    pair = (store, store)
    return {**{f"{n} open": turning(of, n, 0, pair, NUMBER) for n in (1, 10, 100, 300)}, **{f"{n} open, and 1,000 pages of 1": turning(of, n, 1000, pair, NUMBER) for n in (1, 10, 100)}}


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of = i.Search(k.QUERY, 0, print_, ())                       # the model isn't run here
    asked = {(name, what, desk): k.request(way, Limits(slots=300), commands) for store, name in (("l", "lists"), ("c", "compressed")) for what, commands in loads(of, store).items() for desk, way in DESKS.items()}
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for (name, what, desk), output in outputs.items():
        if output != outputs[name, what, "CA29K"]:
            fail(f"{name}, {what}: the desks print different things")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"each search is opened at {NUMBER} and replayed; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | desk | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT if allocated[key] < 1000 else SELDOM).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "desk", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA30L/Right", "CA30L/Controls", *k.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca30l"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca30l", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        callers(program, saved, print_)
        counts(b.build(root, "ca30l", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
