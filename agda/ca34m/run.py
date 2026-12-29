#!/usr/bin/env python3
"""Step CA34M: what any given list of pages (a schedule) needs at a desk that declines, compiled (doc/trace/CA34M.md). Run by hand;
the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

What one desk says comes from the model of ca30m/run.py, and where a caller stops from ca32m/run.py. The model knows no rule for schedules.

1. All schedules of up to 9 transitions by pages of at most 1 to 5: what the client says they need is the least credit with which the
   model of the desk makes all of them. The cheapest are just those whose last page is a full one, or the only one. `early` is among them,
   has as few pages as any schedule, and its first page is the longest that any of the cheapest has.
2. Drawn schedules in searches of any length, also far beyond the end: the least credit for all replies, and the least for all the work,
   found by trying every credit. The client prints what the model says with just that much and with one unit less, and with less of the
   other numbers.
3. No proof is compiled into the client.
4. GHC counts the transitions, in a build without its optimiser.
5. Time, allocation and live data for schedules of the same work. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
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


x: Final = loaded("ca33m")                  # all divisions into pages
w: Final = x.w                              # what a caller sees at one desk, from the model of that desk
p, k, b, i, v, m = w.p, w.k, w.b, w.i, w.v, w.m
Open, Tell, Limits = w.Open, w.Tell, w.Limits
Pages = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34m: {message}")


# 1 ------------------------------------------------------------------------------------------------------------------------------

def least_for(of: "i.Search", at: int, pages: Pages, enough: "Callable[[i.Told], bool]") -> int:          # type: ignore[name-defined]
    """The least credit with which the model of the desk does enough, by halving. That more is never worse is checked for all small ranges,
    and otherwise for ten drawn credits."""
    commands, most = x.commands_for(of, of.text(at), "l", at, pages), 2 * at + sum(pages)

    def is_enough(credit: int) -> bool:
        return enough(w.said(p.DECLINING, Limits(credit), commands))
    low, high = at, most
    while low < high:
        middle = (low + high) // 2
        low, high = (low, middle) if is_enough(middle) else (middle + 1, high)
    others = range(at, most + 1) if most - at < 8 else random.Random(low).sample(range(at, most + 1), 8)
    if any(is_enough(credit) != (credit >= low) for credit in (*others, most)):
        fail(f"{pages} from {at}: {low} isn't a threshold")
    return low


def ran(program: Path, lines: list[str]) -> list[str]:
    with ThreadPoolExecutor(4) as pool:
        return list(pool.map(lambda line: v.ran(program, [line]), lines))


def schedules(program: Path, of: "i.Search") -> None:           # type: ignore[name-defined]
    asked, wanted, ties, all_ = list[str](), list[str](), 0, 0
    at = 7
    if len(of.made) < at + 9:
        fail("the search is too short for all schedules")
    for total, longest in product(range(1, 10), range(1, 6)):
        ways = x.divisions(total, longest)
        needs = {pages: least_for(of, at, pages, lambda told, total=total: told.new == total) for pages in ways}
        if total <= 6:                  # one process for each
            asked += [f"r {at} {' '.join(map(str, pages))}" for pages in ways]
            wanted += [f"{needs[pages]}\n" for pages in ways]
        if any(need != 2 * at + sum(pages[:-1]) for pages, need in needs.items()):
            fail(f"the rule for {total} by {longest} isn't what the desk needs")
        cheapest = [pages for pages in ways if needs[pages] == min(needs.values())]
        if set(cheapest) != {pages for pages in ways if pages[-1] == min(total, longest)}:
            fail(f"the cheapest for {total} by {longest} are {cheapest}")
        limits = Limits(min(needs.values()), allowance=total)
        first = v.ran(program, [f"e {total} {longest} {limits.words()} / {Open(of, of.text(at), store='l').word()}"]).splitlines()
        early = tuple(x.numbers(first[0]))
        if early not in cheapest or len(early) != min(map(len, ways)) or early[0] != max(pages[0] for pages in cheapest):
            fail(f"{early} isn't the best of {cheapest}")
        ties += len(cheapest)
        all_ += len(ways)
    for line, got, want in zip(asked, ran(program, asked), wanted, strict=True):
        if got != want:
            fail(f"{line}: prints {got!r}; expected {want!r}")
    if v.ran(program, ["r 7"]) != "7\n":
        fail("no pages need more than the replay")
    print(f"all {all_} schedules of 1 to 9 by pages of at most 1 to 5: the rule is what the desk needs, and {ties} need the least; the client said it for {len(asked)}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def desks(program: Path, searches: list["i.Search"]) -> None:         # type: ignore[name-defined]
    rng, work = random.Random(61), set[tuple[str, str]]()
    seen = dict.fromkeys(("over before the last page", "over in or after the last page", "replies need more than the work", "declined after the end", "short of commands", "short of transitions", "short of room"), 0)
    for _ in range(300):
        of, store = rng.choice(searches), rng.choice("lc")
        end = len(of.made)
        at = rng.randrange(end + 1)
        pages = tuple(rng.randrange(1, 9) for _ in range(rng.randrange(1, 7)))
        makes = min(sum(pages), end - at)
        work_needs = least_for(of, at, pages, lambda told: told.new == makes)
        replies_need = least_for(of, at, pages, lambda told: len(w.pages_of(told)) == len(pages))
        begin = [at + sum(pages[:n]) for n in range(len(pages))]
        if replies_need != at + min(begin[-1], end):
            fail(f"{pages} from {at} of {end}: all replies need {replies_need}")
        if work_needs != (at + max(n for n in begin if n < end) if makes else at):
            fail(f"{pages} from {at} of {end}: all the work needs {work_needs}")
        seen["over before the last page" if begin[-1] >= end else "over in or after the last page"] += 1
        seen["replies need more than the work"] += replies_need > work_needs
        commands = x.commands_for(of, of.text(at), store, at, pages)
        just = Limits(replies_need, allowance=sum(pages), most=2 + len(pages))
        full = w.said(p.DECLINING, just, commands)
        if len(w.pages_of(full)) != len(pages):
            fail(f"{just} isn't enough for {pages}")
        for limits in (just, replace(just, credit=max(at, replies_need - 1)), replace(just, credit=work_needs), replace(just, credit=max(at, work_needs - 1)),
                       replace(just, most=1 + len(pages)), replace(just, allowance=sum(pages) - 1), replace(just, room=len(full.output) - 1)):
            told = w.said(p.DECLINING, limits, commands)
            seen["declined after the end"] += told.declined > 0 and told.new == end - at
            seen["short of commands"] += limits.most < just.most
            seen["short of transitions"] += limits.allowance < just.allowance and told.new < makes
            seen["short of room"] += limits.room < len(full.output) and told.people != full.people
            work.add((w.request("d", [limits], commands), told.output + "\n"))
    x.all_same(program, work)
    if min(seen.values()) < 20:
        fail(f"some case is rare: {seen}")
    print(f"drawn schedules: {len(work)} runs printed what is expected; {seen}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end, at = len(of.made), 50
    print(f"a search of {end}, from {at}: schedule | credit | replayed | new | transitions that GHC counted")
    for pages, credit in (((1, 15, 15), 116), ((15, 1, 15), 116), ((15, 15, 1), 116), ((15, 15, 1), 130), ((40, 40, 40), 140), ((40, 40, 40), 176)):
        limits, commands = Limits(credit), x.commands_for(of, of.text(at), "l", at, pages)
        told = w.said(p.DECLINING, limits, commands)
        text, made = b.profiled(program, w.request("d", [limits], commands))
        if text != told.output + "\n" or made - told.requests != told.replayed + told.new:
            fail(f"{pages} with {credit}: {made} transitions with {told.requests} calls; expected {told.replayed} and {told.new}")
        print(f"{', '.join(map(str, pages))} | {credit} | {told.replayed} | {told.new} | {made - told.requests}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
WAYS: Final[dict[str, Pages]] = {
    "5,000 and four of 10,000": (5_000, *[10_000] * 4), "10,000, 5,000 and three of 10,000": (10_000, 5_000, *[10_000] * 3), "four of 10,000 and 5,000": (*[10_000] * 4, 5_000),
    "350 of 100 and 10,000": (*[100] * 350, 10_000)}


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, T = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")             # the model isn't run here
    credit = {what: 2 * T + sum(pages[:-1]) for what, pages in WAYS.items()}
    asked = {(name, what): " ".join(("d", Limits(credit[what]).words(), "/", Open(of, of.text(T), store=store).word(), *(f"t 0 p{n},{n}" for n in pages)))
             for store, name in (("l", "lists"), ("c", "compressed")) for what, pages in WAYS.items()}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, str], float](), dict[tuple[str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for key, output in outputs.items():
        if len(sent := [frame for frame in k.heard(output.splitlines()[-1]) if frame[0] == "2"]) != len(WAYS[key[1]]):
            fail(f"{key}: {len(sent)} pages came")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    shown = [f"T is {T}, and 45,000 transitions are wanted; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | schedule | credit | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], p.FREQUENT).live
        shown.append(f"{' | '.join(key)} | {credit[key[1]]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "schedule", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = (*x.PROOFS, "CA34M/Cheapest", "CA34M/Desk", "CA34M/Right", "CA34M/Controls")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca34m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca34m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        searches = [of for query, first in product(i.QUERIES, (0, 3)) if len((of := i.search(saved, print_, query, first)).made) > 9]
        schedules(program, next(of for of in searches if len(of.made) > 15))
        desks(program, searches)
        counts(b.build(root, "ca34m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
