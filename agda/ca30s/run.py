#!/usr/bin/env python3
"""Step CA30S: large pages without the old search, and sums that are kept, at one desk of saved searches, compiled (doc/trace/CA30S.md).
Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30s/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30s/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

What one command does is modelled as in ca29k/run.py, and the desk after it is modelled here, with its sums computed from all searches.
What is printed is compared with the model of ca30m/run.py too, from which the callers come.

1. Random callers with several searches, all pairs of stores, rooms from none to more than enough, and credits around what a replay needs:
   the client prints what is expected, for both ways to deal with a lack of credit, and so does CA30M's desk, which scans. The sums are
   those of a scan after each command and each last frame. The desks that are wrong on purpose print something else.
2. Two searches are saved whenever the room or the commands end, and opened again by a new process: all answers come, each once.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, how often the part of one search is worked out, and the transitions.
5. Time, allocation and live data beside CA30M's desk, which scans, and CA30L's, which keeps the old search. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


counted: Final = loaded("ca30l").entered    # GHC's counts by name. Its model has classes of its own, and isn't used
p: Final = loaded("ca30m")                  # the desk that scans
k: Final = p.k
b, i, v, m = k.b, k.i, k.v, k.m
Open, Tell, Text, Close, Limits = k.Open, k.Tell, k.Text, k.Close, k.Limits
PAIRS: Final = k.PAIRS
HUGE: Final = k.HUGE


@dataclass(frozen=True)
class Way:
    bare: str
    people: str
    sums: str
    scanning: str
    model: tuple[str, str]


KEEPING: Final = Way("b", "s", "a", "m", p.KEEPING)
DECLINING: Final = Way("d", "e", "f", "n", p.DECLINING)
BEFORE, STALE, AHEAD = "lxy"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30s: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Books:
    output: str
    sums: list[tuple[int, int]]
    parts: int = 0                      # worked out by the accounting
    back: int = 0                       # pages that weren't sent, after which the search has to be replayed


def scan(desk: "k.Desk") -> tuple[int, int]:            # type: ignore[name-defined]
    return k.owed(desk), sum(s.aside for _, s in desk.table)


def books(way: Way, limits: "k.Limits", commands: list["i.Command"]) -> Books:          # type: ignore[name-defined]
    desk, room, done = k.Desk(limits.credit, limits.allowance, limits.symbols, limits.slots), limits.room, Books("", [])
    if room < max(len(k.NO_MORE), len(k.FULL)):
        done.output = k.NOTICE if room >= len(k.NOTICE) else ""
        return done
    ending = None
    for at, c in enumerate(commands):
        if at == limits.most:
            ending = k.NO_MORE
            break
        if room < len(k.NOTICE) + k.owed(desk):
            ending = k.FULL
            break
        s = k.one(c, desk)
        held = desk.find(c.place) if isinstance(c, Tell | Close) else None
        paged = isinstance(c, Tell) and c.event[0] == "p"
        ready = held if paged and held and not held.missing and not held.refused else None
        back, parts = desk, len(s.desk.table) - len(desk.table) if isinstance(c, Open) else 0 if held is None else 1 if isinstance(c, Close) else 2
        if ready and ready.number <= desk.free:
            back, parts = replace(desk.put(c.place, replace(ready, missing=ready.number)), free=desk.free - ready.number), 3
        elif ready and way is DECLINING:
            s, parts = k.Served(k.Word("", k.written(7, ready.number, desk.free)), desk), 0
        done.parts += parts
        fits = room >= len(s.word.frame) + k.owed(s.desk)
        frame = s.word.frame if fits else k.NOTICE
        done.output, room = done.output + frame, room - len(frame)
        done.back += not fits and back is not desk
        desk = s.desk if fits or not (paged or isinstance(c, Open)) else replace(back, left=back.left - s.new, symbols=back.symbols - s.read)
        done.sums.append(scan(desk))
    if ending is not None:
        done.output += ending
        left = list(reversed(desk.table))
        for at in range(len(left) + 1):
            frames, aside = scan(replace(desk, table=tuple(left[at:])))
            done.sums.append((frames - 3, aside))
        for name, s in left:
            done.output += k.last_frame(name, k.replay(s, s.missing)[0] if s.missing and not s.refused else s).frame
    return done


def printed(sums: list[tuple[int, int]]) -> str:
    return "".join(f"{frames} {aside}\n" for frames, aside in sums)


# 1 ------------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 180


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(33)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, wrong = list[tuple[str, str]](), {STALE: list[tuple[str, str]](), AHEAD: list[tuple[str, str]]()}
    seen = dict.fromkeys(("replayed since", "kept", "declined", "replayed at the end", "opening withheld", "out of room", "out of commands", "wrong number"), 0)
    pairs = 0
    for n in range(CALLERS):
        commands = p.goes_on(rng, (i.caller if n % 3 == 0 else k.busy)(rng, searches, PAIRS[n % 4]))
        free = k.expected(Limits(), commands)
        opened = sum(int(line.split()[2]) for line in free.lines if line.startswith("opened"))
        for credit in (HUGE, opened + rng.randrange(60), opened + rng.randrange(400)):
            limits = Limits(credit, rng.choice((HUGE, rng.randrange(free.new + 1))), most=rng.choice((99, rng.randrange(len(commands) + 1))), slots=rng.choice((99, 2)))
            need = len(k.expected(limits, commands).output)
            for room in {rng.randrange(need // 2, need + 1), max(need - 1, 0), need}:
                full = replace(limits, room=room)
                for way in (KEEPING, DECLINING):
                    told, now = p.expected(way.model, full, commands), books(way, full, commands)
                    if told.output != now.output or told.back != now.back:
                        fail(f"the models differ: {told.output}, {now.output}")
                    work += [(k.request(way.bare, full, commands), now.output), (k.request(way.people, full, commands), told.people),
                             (k.request(way.scanning, full, commands), now.output), (k.request(way.sums, full, commands), printed(now.sums))]
                    pairs += len(now.sums)
                    for what, here in (("replayed since", told.back and told.replayed > told.late), ("kept", told.kept), ("declined", told.declined), ("replayed at the end", told.back and told.late),
                                       ("opening withheld", told.undone), *((x, x in told.people) for x in list(seen)[5:])):
                        seen[what] += bool(here)
                    if way is KEEPING and now.back:
                        wrong[STALE].append((k.request(STALE, full, commands), printed(now.sums)))
                        wrong[AHEAD].append((k.request(AHEAD, full, commands), now.output))

    def compare(item: tuple[str, str]) -> None:
        asked, want = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
        other = {way: sum(pool.map(lambda x: v.ran(program, [x[0]]) != x[1], asked)) for way, asked in wrong.items()}
    if min(seen.values()) < 20 or min(other.values()) < 5:
        fail(f"the callers hardly reach some case: {seen}, {other}")
    print(f"callers: {len(work)} runs printed what is expected, of {CALLERS} callers, and {pairs} pairs of sums were those of a scan; runs that show each case: {seen}")
    print(f"the wrong desks: of {len(wrong[STALE])} runs with a page after which the search has to be replayed, {other[STALE]} had other sums if the replay is forgotten, "
          f"and {other[AHEAD]} sent something else if the sums are those of the page")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    print("open searches, and commands | desk | parts worked out | made again | new | transitions that GHC counted")
    for open_ in (1, 4, 16):
        opening = [c for n in range(open_) for c in (Open(of, of.text(20), store="lc"[n % 2]), Tell(n, "w20"))]
        # The long page is one symbol too long, and its search is replayed. The last one isn't sent either, and is replayed at the end.
        asked = [*opening, *[Tell(n % open_, "p1,1") for n in range(16)], Tell(0, "p99,60"), Tell(0, "w99"), Close(open_ - 1), Tell(0, "p99,60"), Text(0)]
        roomy = Limits(most=len(asked) - 1)
        room = next(r for r in range(len(k.expected(roomy, asked).output), 0, -1) if books(KEEPING, replace(roomy, room=r), asked).back == (2 if open_ > 1 else 1))
        limits = replace(roomy, room=room)
        told, now = p.expected(p.KEEPING, limits, asked), books(KEEPING, limits, asked)
        for desk, way in (("CA30M", KEEPING.scanning), ("both", KEEPING.bare)):
            text, count = counted(program, k.request(way, limits, asked))
            parts, made = count("for-one", r"CA29K\.Room"), b.profiled(program, k.request(way, limits, asked))[1] - told.requests
            if text != told.output or desk == "both" and parts != now.parts or made != told.replayed + told.new:
                fail(f"{open_} open, {desk}: {parts} parts, {made} transitions; expected {now.parts}, {told.replayed + told.new}")
            print(f"{open_}, {len(asked) - 1} | {desk} | {parts} | {told.replayed} | {told.new} | {made}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = b.FREQUENT                        # every collection sees all live data; not timed
SELDOM: Final = ("-G1", "-A4m", "-F0.1")            # for runs that allocate over 1 GB, which would take minutes otherwise
DESKS: Final = {"CA30M, scans": KEEPING.scanning, "CA30L, keeps the old search": BEFORE, "both": KEEPING.bare}


def loads(of: "i.Search", store: str, number: int) -> dict[str, tuple["k.Limits", list["i.Command"]]]:         # type: ignore[name-defined]
    def opened(n: int) -> list["i.Command"]:            # type: ignore[name-defined]
        return [c for name in range(n) for c in (Open(of, of.text(100), store=store), Tell(name, "w100"))]
    def small(n: int) -> list["i.Command"]:             # type: ignore[name-defined]
        return [Tell(name % n, "p1,1") for name in range(1000)]
    large = Tell(0, "p99999,50000")
    unsent = p.loads(number, of.text(number), store, of)["a page of 50,000, not sent, and the end"]
    return {"one open, and 1,000 pages of 1": (Limits(), [*opened(1), *small(1)]),
            "100 open, and 1,000 pages of 1": (Limits(), [*opened(100), *small(100)]),
            "a page of 50,000 that isn't sent, and the end": (unsent.limits, unsent.commands),
            "100 open, a page of 50,000, and 1,000 of 1": (Limits(), [*opened(100), large, *small(100)])}


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, number = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")         # the model isn't run here
    asked = {(name, what, desk): k.request(way, limits, commands) for store, name in (("l", "lists"), ("c", "compressed")) for what, (limits, commands) in loads(of, store, number).items() for desk, way in DESKS.items()}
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
        if output != outputs[name, what, "both"]:
            fail(f"{name}, {what}: the desks print different things")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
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


# 2 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    """As in ca30m/run.py, whose ways have the letters b and d too."""
    p.slices(program, saved, print_)


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA30S/Right", "CA30S/Controls", "CA30L/Right", "CA30L/Controls", *p.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca30s"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca30s", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        slices(program, saved, print_)
        callers(program, saved, print_)
        counts(b.build(root, "ca30s", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
