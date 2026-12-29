#!/usr/bin/env python3
"""Step CA33M: the pages for a fixed credit and a longest page, planned and served by a compiled client (doc/trace/CA33M.md). Run by hand;
the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33m/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33m/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

What one desk says comes from the model of ca30m/run.py, and where a caller stops from ca32m/run.py. The best plans are found here by
trying all ways to divide the transitions into pages, without the rule of `lengths`.

1. Plans: for all small numbers, and budgets around what is needed, the client says what the least credit, commands and transitions are,
   or gives pages that need no more than the least of all divisions.
2. Known targets: with just what is needed all is made, and with less of any of the three the plan is refused. Whatever the client says is
   what is expected, also with little room, damaged texts, targets beyond the end, and other limits.
3. Without a known end: the client comes as far as the best of all lists of pages that a budget allows, in searches of any length.
4. No proof is compiled into the client.
5. GHC counts the transitions, in a build without its optimiser.
6. Time, allocation and live data for one page, several pages, and the short page last. No threshold.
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
from dataclasses import replace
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


w: Final = loaded("ca32m")                  # what a caller sees at one desk, from the model of that desk
p, k, b, i, v, m = w.p, w.k, w.b, w.i, w.v, w.m
Open, Tell, Limits = w.Open, w.Tell, w.Limits
Needs = tuple[int, int, int]                # credit, commands, new transitions


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33m: {message}")


# The best of all divisions ------------------------------------------------------------------------------------------------------

@cache
def divisions(wanted: int, longest: int) -> list[tuple[int, ...]]:
    """All ways to make so many transitions by pages of 1 to `longest`."""
    if wanted == 0:
        return [()]
    return [(n, *rest) for n in range(1, min(wanted, longest) + 1) for rest in divisions(wanted - n, longest)]


def begins(at: int, pages: tuple[int, ...]) -> int:
    """The largest number at which one of these pages begins."""
    return max([at + sum(pages[:n]) for n in range(len(pages))], default=0)


@cache
def best(at: int, wanted: int, longest: int) -> Needs:
    ways = divisions(wanted, longest)
    return at + min(begins(at, pages) for pages in ways), 2 + min(map(len, ways)), wanted


def numbers(line: str) -> list[int]:
    return [int(x) for x in line.split()[1:]]


def all_same(program: Path, work: set[tuple[str, str]]) -> None:
    def compare(item: tuple[str, str]) -> None:
        if (printed := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {printed!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, sorted(work)))


# 1 ------------------------------------------------------------------------------------------------------------------------------

def plans(program: Path, of: "i.Search") -> None:           # type: ignore[name-defined]
    seen = dict.fromkeys(("nothing left", "no length", "needs", "pages"), 0)
    asked = [(at, wanted, longest) for at, wanted, longest in product((0, 1, 2, 5, 9), range(10), range(6))]

    def one(what: tuple[int, int, int]) -> dict[str, int]:
        at, wanted, longest = what
        found = dict.fromkeys(seen, 0)
        need = best(at, wanted, longest) if wanted and longest else (3, 3, 3)
        for less in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-3, -2, -4)):
            credit, commands, new = (max(0, n - x) for n, x in zip(need, less, strict=True))
            first = v.ran(program, [f"g {at} {wanted} {longest} {Limits(credit, allowance=new, most=commands).words()} / {Open(of, of.text(min(at, len(of.made))), store='l').word()}"]).splitlines()[0]
            word = "nothing left" if not wanted else "no length" if not longest else "needs" if any(got < n for got, n in zip((credit, commands, new), need, strict=True)) else "pages"
            if not first.startswith(word):
                fail(f"{what} with {credit}, {commands}, {new}: {first}, and not {word}")
            if word == "needs" and tuple(numbers(first)) != need:
                fail(f"{what}: {first}, but the least of all divisions is {need}")
            if word == "pages":
                pages = tuple(numbers(first))
                if sum(pages) != wanted or max(pages) > longest or at + begins(at, pages) != need[0] or 2 + len(pages) != need[1]:
                    fail(f"{what}: {pages} isn't as good as the best, {need}")
            found[word] += 1
        return found
    with ThreadPoolExecutor(4) as pool:
        for found in pool.map(one, asked):
            for word, n in found.items():
                seen[word] += n
    print(f"plans: for {len(asked)} triples of a number, a target and a longest page no division into pages is better; replies: {seen}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def lines(pages: tuple[int, ...]) -> str:
    return "".join(("pages", *(f" {n}" for n in pages), "\n"))


def commands_for(of: "i.Search", text: str, store: str, at: int, pages: tuple[int, ...]) -> list["i.Command"]:           # type: ignore[name-defined]
    return [Open(of, text, store=store), Tell(0, f"w{at}"), *(Tell(0, f"p{n},{n}") for n in pages)]


def targets(program: Path, searches: list["i.Search"]) -> None:         # type: ignore[name-defined]
    rng, work = random.Random(53), set[tuple[str, str]]()
    seen = dict.fromkeys(("all with just enough", "refused with one less", "beyond the end", "declined where the plan was not asked", "withheld", "out of room", "damaged", "other query", "several pages"), 0)
    for _ in range(600):
        of, store = rng.choice(searches), rng.choice("lc")
        end = len(of.made)
        at, longest = rng.randrange(end + 1), rng.randrange(1, 12)
        wanted = rng.randrange(1, 13) if rng.random() < 0.3 else rng.randrange(1, max(2, end - at + 1))
        first = (wanted - 1) % longest + 1
        pages = (first, *[longest] * ((wanted - first) // longest))
        need = (at + max(at, at + wanted - longest), 2 + len(pages), wanted)
        text = of.text(at)
        commands = commands_for(of, text, store, at, pages)
        just = Limits(need[0], allowance=need[2], most=need[1])
        told = w.said(p.DECLINING, just, commands)
        shown = w.pages_of(told)
        makes = min(wanted, end - at)
        if len(shown) != len(pages) or (told.replayed, told.new) != (at, makes) or told.declined:
            fail(f"{just} for {wanted} from {at} of {end} in {pages}: {told.people}")
        if wanted <= end - at and shown != w.suffix(of, at, [f"p99,{n}" for n in pages])[0]:
            fail(f"other pages than those of the search that never stopped: {shown}")
        seen["all with just enough"] += 1
        seen["beyond the end"] += wanted > end - at
        seen["several pages"] += len(pages) > 1
        room = len(told.output)
        for limits in (just, replace(just, room=room), replace(just, room=rng.randrange(room + 60)), replace(just, slots=0), replace(just, symbols=len(text) - 1), Limits()):
            told = w.said(p.DECLINING, limits, commands)
            work.add((f"g {at} {wanted} {longest} {limits.words()} / {commands[0].word()}", lines(pages) + told.people))
            for word in ("withheld", "out of room"):
                seen[word] += any(line.startswith(word) for line in told.lines)
        for less in (replace(just, credit=need[0] - 1), replace(just, most=need[1] - 1), replace(just, allowance=wanted - 1)):
            if less.credit < 0:         # nothing was needed
                continue
            work.add((f"g {at} {wanted} {longest} {less.words()} / {commands[0].word()}", f"needs {need[0]} {need[1]} {need[2]}\n"))
            seen["refused with one less"] += 1
            # Whoever asks for these pages all the same doesn't get them all.
            anyway = w.said(p.DECLINING, less, commands)
            if anyway.new >= wanted:
                fail(f"{less} makes {anyway.new}, and {need} should be needed")
            seen["declined where the plan was not asked"] += anyway.declined > 0
        other = rng.choice([x for x in searches if x.query != of.query])
        for word, wrong in (("other query", Open(other, text, store=store)), ("damaged", Open(of, text[:-2] + ("1." if text[-2] != "1" else "2."), store=store))):
            told = w.said(p.DECLINING, Limits(), [wrong, *commands[1:]])
            if told.new or told.replayed:
                fail(f"the model makes something of a wrong text: {told.people}")
            seen[word] += any(line.startswith(word) for line in told.lines)
            work.add((f"g {at} {wanted} {longest} {Limits().words()} / {wrong.word()}", lines(pages) + told.people))
    all_same(program, work)
    if min(seen.values()) < 20:
        fail(f"some case is rare: {seen}")
    print(f"targets: {len(work)} runs printed what is expected; {seen}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

@cache
def furthest(at: int, end: int, longest: int, credit: int, commands: int, new: int) -> int:
    """By trying every length for every page: how far the desk comes, if the next page begins at `at` and so much is free."""
    if commands == 0 or at > credit:
        return at
    return max((furthest(min(end, at + n), end, longest, credit, commands - 1, new - min(n, end - at)) for n in range(1, longest + 1) if min(n, end - at) and n <= new), default=at)


def unknown(program: Path, searches: list["i.Search"]) -> None:         # type: ignore[name-defined]
    rng, work = random.Random(54), set[tuple[str, str]]()
    seen = dict.fromkeys(("credit", "commands", "transitions", "over", "cut", "nothing"), 0)
    for _ in range(1500):
        of, store = rng.choice(searches), rng.choice("lc")
        end = len(of.made)
        at, longest = rng.randrange(end + 1), rng.randrange(1, 9)
        limits = Limits(rng.randrange(at, 2 * at + 30), allowance=rng.randrange(1, 40), most=rng.randrange(2, 9))
        free, pages_left = limits.credit - at, limits.most - 2
        reach = free + longest - at if free >= at else 0
        most = min(reach, pages_left * longest, limits.allowance)
        first = (most - 1) % longest + 1
        pages = (first, *[longest] * ((most - first) // longest)) if most else ()
        told = w.said(p.DECLINING, limits, commands_for(of, of.text(at), store, at, pages))
        if at + told.new != furthest(at, end, longest, free, pages_left, limits.allowance):
            fail(f"{limits} from {at} of {end} by {longest}: {pages} make {told.new}, and the best is {furthest(at, end, longest, free, pages_left, limits.allowance)}")
        if told.declined:
            fail(f"a page is declined: {told.people}")
        last = w.pages_of(told)[-1:]
        over = bool(last) and last[0].endswith("exhausted")
        if last and over != (at + most >= end):
            fail(f"the last status is wrong: {told.people}")
        seen["over" if over else "cut" if last else "nothing"] += 1
        if most:
            seen["credit" if most == reach else "commands" if most == pages_left * longest else "transitions"] += 1
        work.add((f"u {at} {longest} {limits.words()} / {Open(of, of.text(at), store=store).word()}", lines(pages) + told.people))
    all_same(program, work)
    if min(seen.values()) < 20:
        fail(f"some case is rare: {seen}")
    print(f"without a known end: {len(work)} runs came as far as the best of all lists of pages; what stopped them, and what was said: {seen}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end, at, longest = len(of.made), 50, 15
    print(f"a search of {end}, from {at}, pages of at most {longest}: target | credit | replayed | new | transitions that GHC counted")
    for (wanted, store), less in product(product((15, 45, 46, end - at), "lc"), (0, 1)):
        first = (wanted - 1) % longest + 1
        pages = (first, *[longest] * ((wanted - first) // longest))
        limits = Limits(at + max(at, at + wanted - longest) - less)
        commands = commands_for(of, of.text(at), store, at, pages)
        told = w.said(p.DECLINING, limits, commands)
        text, made = b.profiled(program, w.request("d", [limits], commands))
        if text != told.output + "\n" or made - told.requests != told.replayed + told.new or (less == 0) != (told.new == wanted):
            fail(f"to {wanted} with {limits.credit}: {made} transitions with {told.requests} calls; expected {told.replayed} and {told.new}")
        print(f"{wanted}, {store} | {limits.credit} | {told.replayed} | {told.new} | {made - told.requests}")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
WANTED: Final = 45_000


def loads(of: "i.Search", store: str, T: int) -> dict[str, tuple[str, int]]:            # type: ignore[name-defined]
    ways = {"one page": (WANTED,), "five pages, the short one first": (5_000, *[10_000] * 4), "five pages, the short one last": (*[10_000] * 4, 5_000),
            "45 pages": (1_000,) * 45, "450 pages": (100,) * 450}
    opening, all_ = Open(of, of.text(T), store=store), dict[str, tuple[str, int]]()
    for what, pages in ways.items():
        credit = T + begins(T, pages)
        all_[what] = " ".join(("d", Limits(credit).words(), "/", opening.word(), *(f"t 0 p{n},{n}" for n in pages))), credit
    return all_


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, T = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")             # the model isn't run here
    asked = {(name, what): load for store, name in (("l", "lists"), ("c", "compressed")) for what, load in loads(of, store, T).items()}
    enough = Limits(10**9, allowance=10**9, most=10**9).words()
    asked |= {("no desk", f"a plan of {pages:,} pages"): (f"h {T} {pages * 10} 10 {enough} /", 0) for pages in (1_000, 100_000, 1_000_000)}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, str], float](), dict[tuple[str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key][0])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for key, output in outputs.items():
        if key[0] == "no desk":
            if f"{int(output):,}" not in key[1]:
                fail(f"{key}: {output}")
        elif len(sent := [frame for frame in k.heard(output.splitlines()[-1]) if frame[0] == "2"]) != asked[key][0].count("t 0 p"):
            fail(f"{key}: {len(sent)} pages came")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    shown = [f"T is {T}, and {WANTED:,} transitions are wanted; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | credit | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key][0], p.FREQUENT).live
        shown.append(f"{' | '.join(key)} | {asked[key][1]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = (*w.PROOFS, "CA33M/Right", "CA33M/Reach", "CA33M/Lengths", "CA33M/Controls")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca33m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca33m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        searches = [of for query, first in product(i.QUERIES, (0, 3)) if len((of := i.search(saved, print_, query, first)).made) > 9]
        plans(program, searches[0])
        targets(program, searches)
        unknown(program, searches)
        counts(b.build(root, "ca33m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
