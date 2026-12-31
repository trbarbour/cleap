#!/usr/bin/env python3
"""Step CA36M: the credit for pages if only the beginning of a search's trace is known, compiled (doc/trace/CA36M.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The model of the desk is that of ca30m/run.py, and where pages stop along a whole trace is counted by ca35m/run.py. What is expected for a
beginning is the most that any of its completions needs, and these are all written out. No rule for the worst one is in this file.

1. All beginnings of up to 4 entries, with every end from 0 to 7 and with none: the client's credit is the most that any completion needs, and
   it refuses just the ends that none has. A longer beginning never needs more.
2. Real searches: the client records a beginning and plans with it. With just that credit the model and the client say all pages. The same
   search without another answer is one with the same beginning and the same end. There the model of the desk needs all of the credit.
3. No proof is compiled into the client.
4. GHC counts the transitions that a beginning costs.
5. Time, allocation and live data of recording, planning and the pages. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from functools import cache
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


y: Final = loaded("ca35m")                  # traces, and what whole ones need
x: Final = y.x
w: Final = x.w                              # what a caller sees at one desk, from the model of that desk
p, k, b, i, v, m = w.p, w.k, w.b, w.i, w.v, w.m
Open, Tell, Limits, stops, word = w.Open, w.Tell, w.Limits, y.stops, y.word
Pages = tuple[tuple[int, int], ...]         # answers and transitions, at most
Trace = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36m: {message}")


def asks(at: int, begin: Trace, end: int | None, pages: Pages) -> str:
    return f"b {at} t{word(begin)}{'' if end is None else f' e {end}'}{''.join(f' {k_} {n}' for k_, n in pages)}"


# 1 ------------------------------------------------------------------------------------------------------------------------------

@cache
def before_last(trace: Trace, pages: Pages) -> int:
    return sum(stops(trace, pages)[:-1])


def most(begin: Trace, end: int | None, pages: Pages) -> int | None:
    """The most that comes before the last page in any completion. Without an end these are all as long as no page can go beyond."""
    lengths = [end - len(begin)] if end is not None else [sum(quota for _, quota in pages)]
    return max((before_last(begin + later, pages) for length in lengths if length >= 0 for later in product((False, True), repeat=length)), default=None)


def beginnings(program: Path) -> None:
    rng, work = random.Random(97), set[tuple[str, str]]()
    seen = dict.fromkeys(("no such end", "less than without entries", "less with the end", "quota zero", "no answer wanted", "as many answers and another credit"), 0)
    lists = [pages for count in (1, 2, 3) for pages in rng.sample(list(product(product(range(3), range(4)), repeat=count)), (12, 24, 24)[count - 1])]
    longer = 0
    for pages in lists:
        needs = {(begin, end): most(begin, end, pages) for length in range(5) for begin in product((False, True), repeat=length) for end in (None, *range(8))}
        for (begin, end), need in needs.items():
            at = len(work) % 23
            seen["no such end"] += need is None
            if need is not None:
                empty = needs[(), end]
                assert empty is not None
                seen["less than without entries"] += need < empty
                seen["less with the end"] += end is not None and need < (needs[begin, None] or 0)
                if begin and end != len(begin) - 1:
                    shorter = needs[begin[:-1], end]
                    longer += 1
                    if shorter is None or need > shorter:
                        fail(f"{pages}: {begin} needs {need}, and without its last entry {shorter}")
                seen["as many answers and another credit"] += any(need != needs[other, end] for other in product((False, True), repeat=len(begin)) if sum(other) == sum(begin))
            seen["quota zero"] += any(not quota for _, quota in pages)
            seen["no answer wanted"] += any(not wanted for wanted, _ in pages)
            if rng.random() < 0.35:
                work.add((asks(at, begin, end, pages), "no such end" if need is None else f"{2 * at + need}"))
    ran = {line: (v.ran(program, [line]).rstrip("\n").split("| ")[-1], want) for line, want in sorted(work)}
    if wrong := {line: what for line, what in ran.items() if what[0] != what[1]}:
        fail(f"{len(wrong)} wrong, among them {next(iter(wrong.items()))}")
    for line, want in ((asks(7, (), None, ()), "| 7\n"), (asks(7, (True,), 0, ()), "no such end\n")):
        if v.ran(program, [line]) != want:
            fail(f"{line} prints something else")
    if min(seen.values()) < 100:
        fail(f"some case is rare: {seen}")
    print(f"beginnings: {len(lists)} lists of pages with 31 beginnings and 9 ends each, and {len(work)} of them asked of the client. It gives the most that any completion needs. "
          f"One entry more never needed more, in {longer} pairs; {seen}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def desks(program: Path, searches: list["i.Search"]) -> None:         # type: ignore[name-defined]
    rng, work = random.Random(101), set[tuple[str, str]]()
    seen = dict.fromkeys(("nothing known", "all known", "between", "end known", "less than the caps say", "the search itself needs less", "the search itself needs all", "one unit less is too little for the twin"), 0)
    for _ in range(300):
        of, store = rng.choice(searches), rng.choice("lc")
        end = len(of.made)
        at = rng.randrange(1, end)
        pages = tuple((rng.choice((1, 1, 1, 2, 3)), rng.randrange(1, 13)) for _ in range(rng.randrange(1, 7)))
        known = min(rng.choice((0, *[rng.randrange(1, 40)] * 5, 999)), end - at)
        trace = tuple(bool(answer) for answer in of.made[at:])
        told_end = known == end - at or rng.random() < 0.5              # whoever sees that the search is over knows the end
        begin = trace[:known]
        line = asks(at, begin, end - at if told_end else None, pages)
        need = int(v.ran(program, [line]).split("| ")[-1])
        work.add((f"o {known} {of.first} {at} {y.commands_for(of, 'l', at, pages)[0].word()}", word(begin) + "\n"))
        # The same search up to there, and no answer behind it. If its end may be anywhere, it is far away.
        twin = i.Search(of.query, of.first, of.print_, of.made[:at + known] + (type(of.made)(() for _ in range(end - at - known if told_end else 200))))
        its, twins = y.least_for(of, at, pages), y.least_for(twin, at, pages)
        if twins != need or its > need:
            fail(f"{line}: the client says {need}, the search needs {its}, and its twin {twins}")
        caps = 2 * at + sum(quota for _, quota in pages[:-1])
        seen["nothing known"] += not known
        seen["all known"] += known == end - at
        seen["between"] += 0 < known < end - at
        seen["end known"] += told_end
        seen["less than the caps say"] += need < caps
        seen["the search itself needs less"] += its < need
        seen["the search itself needs all"] += its == need
        if need > 2 * at:
            seen["one unit less is too little for the twin"] += len(w.pages_of(w.said(p.DECLINING, Limits(need - 1), y.commands_for(twin, "l", at, pages)))) < len(pages)
        commands = y.commands_for(of, store, at, pages)
        told = w.said(p.DECLINING, Limits(need), commands)
        if len(w.pages_of(told)) != len(pages):
            fail(f"{line}: {need} isn't enough")
        work.add((w.request("d", [Limits(need)], commands), told.output + "\n"))
    x.all_same(program, work)
    if min(seen.values()) < 20:
        fail(f"some case is rare: {seen}")
    print(f"real searches: 300 plans, and {len(work)} other runs printed what is expected; {seen}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end, at, pages = len(of.made), 50, ((1, 40),) * 3
    trace = tuple(bool(answer) for answer in of.made[at:])
    print(f"a search of {end}, from {at}, with answers after {[n + 1 for n, answer in enumerate(of.made) if answer]}; three pages of one answer within 40")
    print("entries | transitions for them, as GHC counts | credit | replayed | new | all together")
    for known in (0, 20, 21, 53, 54, 76):
        begin, spent = trace[:known], 0
        if known:
            text, made = b.profiled(program, f"o {known} 0 {at} {Open(of, of.text(at), store='l').word()}")
            spent = made - 1 - known                        # one call for the opening, and one for each entry
            if text != word(begin) + "\n" or spent != at + known:
                fail(f"{known} entries took {spent}: {text}")
        text, made = b.profiled(program, asks(at, begin, None, pages))
        if made:
            fail(f"to plan took {made} transitions")
        need = int(text.split("| ")[-1])
        commands = y.commands_for(of, "l", at, pages)
        told = w.said(p.DECLINING, Limits(need), commands)
        text, made = b.profiled(program, w.request("d", [Limits(need)], commands))
        if text != told.output + "\n" or made - told.requests != told.replayed + told.new or len(w.pages_of(told)) != len(pages):
            fail(f"with {need}: {made} transitions with {told.requests} calls; expected {told.replayed} and {told.new}")
        print(f"{known} | {spent} | {need} | {told.replayed} | {told.new} | {spent + told.replayed + told.new}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ONE_EACH: Final[Pages] = ((1, 10_000),) * 5
KNOWN: Final = (0, 1_000, 5_000, 10_690)


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, T = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")             # the model isn't run here

    def record(known: int) -> str:
        return f"o {known} 0 {T} {Open(of, of.text(T), store='l').word()}"
    begins = {known: tuple(c == "1" for c in v.ran(program, [record(known)]).strip()) for known in KNOWN}
    credit = {known: int(v.ran(program, [asks(T, begin, None, ONE_EACH)]).split("| ")[-1]) for known, begin in begins.items()}

    def desk(known: int) -> str:
        return " ".join(("d", Limits(credit[known]).words(), "/", *(c.word() for c in y.commands_for(of, "l", T, ONE_EACH) if c.word() != f"t 0 w{T}")))
    asked: dict[tuple[str, int], str] = {}
    for known in KNOWN:
        if known:
            asked["record the entries", known] = record(known)
        asked["plan with them", known] = asks(T, begins[known], None, ONE_EACH)
        asked["the pages with that credit", known] = desk(known)
    times: dict[tuple[str, int], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, int], float](), dict[tuple[str, int], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    if len({output for key, output in outputs.items() if key[0].startswith("the pages")}) != 1:
        fail("the pages differ")
    if len([frame for frame in k.heard(outputs["the pages with that credit", 0].splitlines()[-1]) if frame[0] == "2"]) != len(ONE_EACH):
        fail("not all pages came")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    shown = [f"T is {T}, with five pages of one answer within 10,000; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             f"answers among the entries: {', '.join(f'{sum(begin)} in {known}' for known, begin in begins.items())}",
             "what | entries | credit | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], p.FREQUENT).live
        shown.append(f"{key[0]} | {key[1]} | {credit[key[1]]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what", "entries", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = (*y.PROOFS, "CA36M/Worst", "CA36M/Same", "CA36M/Real", "CA36M/Right", "CA36M/Controls", "CA36M/Closed")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca36m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca36m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        searches = [of for query, first in product(i.QUERIES, (0, 3)) if len((of := i.search(saved, print_, query, first)).made) > 9]
        beginnings(program)
        desks(program, searches)
        counts(b.build(root, "ca36m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
