#!/usr/bin/env python3
"""Step CA35M: what pages with an answer quota need at a desk that declines, compiled (doc/trace/CA35M.md). Run by hand;
the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

What one desk says comes from the model of ca30m/run.py, and where a caller stops from ca32m/run.py. The model knows no rule for credit.

1. Traces: all of up to 5 transitions with all lists of up to 3 small pages, against a second count by places of answers. Drawn ones go to
   the client. More answers never make a page begin later. Among traces with as many answers in earlier places some do.
2. Drawn pages at the desk: the credit by the trace is the least with which the model of the desk sends all of them, found without the
   rule. The client records that trace from its own search. It prints what the model says with just that much of everything and with
   less, and the same for whole pages of the lengths at which these stop.
3. No proof is compiled into the client.
4. GHC counts the transitions, also those that recording a trace takes.
5. Time, allocation and live data for pages with and without an answer quota, and for recording. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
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


x: Final = loaded("ca33m")                  # runs in parallel
w: Final = x.w                              # what a caller sees at one desk, from the model of that desk
p, k, b, i, v, m = w.p, w.k, w.b, w.i, w.v, w.m
Open, Tell, Limits = w.Open, w.Tell, w.Limits
Pages = tuple[tuple[int, int], ...]         # answers and transitions, at most
Trace = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35m: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

def stops(trace: Trace, pages: Pages) -> list[int]:
    """By the places of the answers, and not one transition after the other."""
    lengths, at = list[int](), 0
    for wanted, quota in pages:
        places = [n + 1 for n in range(at, len(trace)) if trace[n]]
        end = min(at + quota, len(trace), places[wanted - 1] if 0 < wanted <= len(places) else len(trace)) if wanted else at
        lengths.append(end - at)
        at = end
    return lengths


def credits(at: int, trace: Trace, pages: Pages) -> tuple[int, int]:
    return 2 * at + sum(stops(trace, pages)[:-1]), 2 * at + sum(quota for _, quota in pages[:-1])


def word(trace: Trace) -> str:
    return "".join("01"[answer] for answer in trace)


# 1 ------------------------------------------------------------------------------------------------------------------------------

def traces(program: Path) -> None:
    rng, all_, sooner, later, asked = random.Random(83), 0, 0, 0, list[tuple[str, str]]()
    for length in range(6):
        ways = list(product((False, True), repeat=length))
        for count in range(1, 4):
            lists = list(product(product(range(3), range(4)), repeat=count))
            for pages in lists if count < 3 else rng.sample(lists, 150):
                begins = {trace: sum(stops(trace, pages)[:-1]) for trace in ways}
                all_ += len(ways)
                if max(begins.values()) > sum(quota for _, quota in pages[:-1]):
                    fail(f"{pages}: {begins}")
                for few in ways:
                    for more in ways:
                        if all(a <= b for a, b in zip(few, more)):
                            if begins[more] > begins[few]:
                                fail(f"{pages} begin later with {more} than with {few}")
                            sooner += begins[more] < begins[few]
                        elif sum(few) == sum(more) and all(sum(few[:n]) <= sum(more[:n]) for n in range(length)):
                            later += begins[more] > begins[few]
                trace = rng.choice(ways)
                if rng.random() < 0.3:
                    at = rng.randrange(20)
                    lengths, needs = stops(trace, pages), credits(at, trace, pages)
                    asked.append((f"s {at} t{word(trace)} {' '.join(f'{k} {n}' for k, n in pages)}", f"{''.join(f'{n} ' for n in lengths)}| {needs[0]} {needs[1]}\n"))
    if min(sooner, later) < 100:
        fail(f"some case is rare: {sooner}, {later}")
    asked.append(("s 7 t0101", "| 7 7\n"))
    x.all_same(program, set(asked))
    print(f"traces: {all_} of a trace and its pages, {len(asked)} of them asked of the client. More answers made the last page begin sooner in {sooner} pairs, and later in none. "
          f"As many answers in earlier places made it begin later in {later} pairs")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def commands_for(of: "i.Search", store: str, at: int, pages: Pages) -> list["i.Command"]:           # type: ignore[name-defined]
    return [Open(of, of.text(at), store=store), Tell(0, f"w{at}"), *(Tell(0, f"p{k},{n}") for k, n in pages)]


def least_for(of: "i.Search", at: int, pages: Pages) -> int:          # type: ignore[name-defined]
    """The least credit with which the model of the desk sends all pages, by trying every one."""
    commands = commands_for(of, "l", at, pages)
    enough = [credit for credit in range(at, 2 * at + sum(n for _, n in pages) + 1) if len(w.pages_of(w.said(p.DECLINING, Limits(credit), commands))) == len(pages)]
    if enough != list(range(enough[0], enough[0] + len(enough))):
        fail(f"{pages} from {at}: more credit is worse")
    return enough[0]


def desks(program: Path, searches: list["i.Search"]) -> None:         # type: ignore[name-defined]
    rng, work = random.Random(89), set[tuple[str, str]]()
    seen = dict.fromkeys(("a page stopped at an answer", "a page stopped at its cap", "less than the caps say", "a page after the end", "the last answer, and not the end", "one unit less", "short of commands", "short of transitions", "short of room"), 0)
    for _ in range(300):
        of, store = rng.choice(searches), rng.choice("lc")
        end = len(of.made)
        at = rng.randrange(end + 1)
        pages = tuple((rng.choice((1, 1, 1, 2, 3)), rng.randrange(1, 13)) for _ in range(rng.randrange(1, 7)))
        trace = tuple(bool(answer) for answer in of.made[at:])
        lengths, (need, caps) = stops(trace, pages), credits(at, trace, pages)
        if (least := least_for(of, at, pages)) != need or need > min(caps, at + end):
            fail(f"{pages} from {at} of {end}: {least} is needed, and by the trace {need}")
        ends = [at + sum(lengths[:n + 1]) for n in range(len(pages))]
        for (_, quota), length, stop in zip(pages, lengths, ends):
            seen["a page stopped at an answer"] += length < quota and stop < end
            seen["a page stopped at its cap"] += length == quota
            seen["a page after the end"] += not length
            seen["the last answer, and not the end"] += length > 0 and stop < end and trace[stop - at - 1] and not any(trace[stop - at:])
        seen["less than the caps say"] += need < caps
        commands, whole = commands_for(of, store, at, pages), commands_for(of, store, at, tuple((n, n) for n in lengths))
        cap = sum(quota for _, quota in pages)
        just = Limits(need, allowance=cap, most=2 + len(pages))
        full = w.said(p.DECLINING, just, commands)
        if len(w.pages_of(full)) != len(pages) or full.new != sum(lengths):
            fail(f"{just} isn't enough for {pages}")
        for limits in (just, replace(just, credit=max(at, need - 1)), replace(just, most=1 + len(pages)), replace(just, allowance=cap - 1), replace(just, room=len(full.output)), replace(just, room=len(full.output) - 1)):
            told = w.said(p.DECLINING, limits, commands)
            sent = len(w.pages_of(told))
            seen["one unit less"] += limits.credit < need and sent < len(pages)
            seen["short of commands"] += limits.most < just.most
            seen["short of transitions"] += limits.allowance < cap and told.new < full.new
            seen["short of room"] += limits.room < len(full.output) and told.people != full.people
            work.add((w.request("d", [limits], commands), told.output + "\n"))
            if limits.allowance == cap:             # the same pages as whole ones
                if w.said(p.DECLINING, limits, whole).output != told.output:
                    fail(f"{pages} and {lengths} are told apart")
                work.add((w.request("d", [limits], whole), told.output + "\n"))
        m_ = rng.choice((0, 1, cap, 999))
        work.add((f"o {m_} {of.first} {at} {commands[0].word()}", word(trace[:m_]) + "\n"))
    x.all_same(program, work)
    if min(seen.values()) < 20:
        fail(f"some case is rare: {seen}")
    print(f"drawn pages: {len(work)} runs printed what is expected; {seen}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end, at = len(of.made), 50
    trace = tuple(bool(answer) for answer in of.made[at:])
    print(f"a search of {end}, from {at}, with answers after {[n + 1 for n, answer in enumerate(of.made) if answer]}")
    print("answers and transitions of each page | they stop after | credit | replayed | new | transitions that GHC counted")
    for pages in (((15, 15),) * 3, ((1, 15),) * 3, ((2, 15),) * 3, ((1, 40),) * 6):
        lengths, (need, _) = stops(trace, pages), credits(at, trace, pages)
        for credit in (need, need - 1):
            limits, commands = Limits(credit), commands_for(of, "l", at, pages)
            told = w.said(p.DECLINING, limits, commands)
            text, made = b.profiled(program, w.request("d", [limits], commands))
            if text != told.output + "\n" or made - told.requests != told.replayed + told.new:
                fail(f"{pages} with {credit}: {made} transitions with {told.requests} calls; expected {told.replayed} and {told.new}")
            print(f"{len(pages)} of {pages[0]} | {lengths} | {credit} | {told.replayed} | {told.new} | {made - told.requests}")
    text, made = b.profiled(program, f"o 999 0 {at} {Open(of, of.text(at), store='l').word()}")
    if text != word(trace) + "\n":
        fail(f"the recorded trace is {text}")
    calls = 1 + (end - at) + 1                  # the opening, one for each transition, and one that finds none
    if made - calls != end:
        fail(f"recording took {made} with {calls} calls")
    print(f"recording all from {at} on: {made - calls} transitions that GHC counted, for {at} and {end - at}, with {calls} calls")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ONE_EACH: Final[Pages] = ((1, 10_000),) * 5


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, T = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")             # the model isn't run here

    def desk(store: str, credit: int, pages: Pages) -> str:
        return " ".join(("d", Limits(credit).words(), "/", *(c.word() for c in commands_for(of, store, T, pages) if c.word() != f"t 0 w{T}")))

    def ends_of(output: str) -> list[int]:
        return [int(frame[1]) for frame in k.heard(output.splitlines()[-1]) if frame[0] == "2"]
    ends = ends_of(v.ran(program, [desk("l", 10 ** 7, ONE_EACH)]))
    if len(ends) != len(ONE_EACH):
        fail(f"{len(ends)} pages came")
    lengths = [b_ - a_ for a_, b_ in zip([T, *ends], ends)]
    need = T + ends[-2]
    if len(ends_of(v.ran(program, [desk("l", need - 1, ONE_EACH)]))) != len(ONE_EACH) - 1:
        fail("one unit less is enough, too")
    long = ends[-1] - T
    asked: dict[tuple[str, str], str] = {}
    for store, name in (("l", "lists"), ("c", "compressed")):
        asked[name, "one answer within 10,000, five times"] = desk(store, need, ONE_EACH)
        asked[name, "whole pages of the same lengths"] = desk(store, need, tuple((n, n) for n in lengths))
    asked["lists", "the trace alone"] = f"o {long} 0 {T} {Open(of, of.text(T), store='l').word()}"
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
        if key[1] == "the trace alone":
            trace = tuple(c == "1" for c in output.strip())
            if len(trace) != long or stops(trace, ONE_EACH) != lengths:
                fail(f"the trace has {len(trace)} transitions, and the pages stop after {stops(trace, ONE_EACH)}")
        elif ends_of(output) != ends:
            fail(f"{key}: the pages end at {ends_of(output)}, and not at {ends}")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    shown = [f"T is {T}, and the pages make {', '.join(map(str, lengths))}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             f"the credit is {need}, and by the caps {credits(T, (), ONE_EACH)[1]}",
             "stores | pages | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], p.FREQUENT).live
        shown.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "pages", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = (*x.PROOFS, "CA34M/Cheapest", "CA34M/Desk", "CA34M/Right", "CA34M/Controls", "CA35M/Exact", "CA35M/Last", "CA35M/Desk", "CA35M/Right", "CA35M/Controls")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca35m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca35m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        searches = [of for query, first in product(i.QUERIES, (0, 3)) if len((of := i.search(saved, print_, query, first)).made) > 9]
        traces(program)
        desks(program, searches)
        counts(b.build(root, "ca35m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
