#!/usr/bin/env python3
"""Step CA32M: a search whose page was declined goes on at a second desk with its own budget, compiled (doc/trace/CA32M.md). Run by hand;
the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

What one desk says comes from the model of ca30m/run.py. Which desks have their turn, where a caller stops, and what must be free, is
worked out here, from the transitions that give answers.

1. One to four desks, with credits, rooms, texts and other limits around what is needed, among them the texts of other queries, damaged
   ones, and numbers that a search doesn't have. The client prints what is expected, for both ways to deal with a lack of credit. With
   the credit that `reserve` says all pages come, as from a search that never stopped, and with one less one of them is declined.
2. Searches that go from desk to desk by their last frames until they are over, with failed attempts between: all answers come, each once,
   and all charges are within the sum of all budgets.
3. No proof is compiled into the client.
4. GHC counts the transitions of both desks, in a build without its optimiser.
5. Time, allocation and live data beside a search that never stopped. No threshold.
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


p: Final = loaded("ca30m")                  # one desk, with both ways, and its model
k, b, i, v, m = p.k, p.b, p.i, p.v, p.m
Open, Tell, Text, Limits = k.Open, k.Tell, k.Text, k.Limits
HUGE: Final = k.HUGE
WAYS: Final = {"keeps": ("k", "p", "a", p.KEEPING), "declines": ("d", "q", "b", p.DECLINING)}       # bare, for people, one desk with commands, the model


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32m: {message}")


def request(way: str, budgets: list["k.Limits"], commands: list["i.Command"]) -> str:           # type: ignore[name-defined]
    """The replay isn't written: the caller asks for it by the number that the desk names."""
    asked = [c for c in commands if way in "ab" or not (isinstance(c, Tell) and c.event[0] == "w")]
    return " ".join((way, *(limits.words() for limits in budgets), "/", *(c.word() for c in asked)))


# What is expected ---------------------------------------------------------------------------------------------------------------

def went_well(at: int, shown: str) -> bool:
    match at:
        case 0: return shown.startswith("opened ")
        case 1: return shown == "there"
        case _: return shown.endswith((" cut", " exhausted")) and not shown.startswith("out of pages")


def said(way: tuple[str, str], limits: "k.Limits", commands: list["i.Command"]) -> "p.Told":            # type: ignore[name-defined]
    """The caller stops at the first word that it didn't ask for, and then no last frames come."""
    told = p.expected(way, limits, commands)
    for at, line in enumerate(told.lines[:len(commands)]):
        shown = line.split(" | ")
        if shown[0] in ("out of commands", "out of room"):
            return told
        if not went_well(at, line.rsplit(" | ", 3)[0]):
            return p.expected(way, limits, commands[:at + 1])
    return told


def pages_of(told: "p.Told") -> list[str]:
    return [shown for line in told.lines if (shown := line.rsplit(" | ", 3)[0]).endswith((" cut", " exhausted"))]            # "out of pages" ends so, too


def tries(way: tuple[str, str], budgets: list["k.Limits"], commands: list["i.Command"]) -> list["p.Told"]:           # type: ignore[name-defined]
    all_: list["p.Told"] = []
    for limits in budgets:
        all_.append(said(way, limits, commands))
        if pages_of(all_[-1]):
            break
    return all_


def suffix(of: "i.Search", at: int, pages: list[str]) -> tuple[list[str], int, int]:            # type: ignore[name-defined]
    """What a search that never stops says of these pages from there, the most that has to be free, and how many it makes."""
    shown, free, begin, end = list[str](), 0, at, len(of.made)
    for page in pages:
        wanted, quota = map(int, page[1:].split(","))
        free, start, answers = max(free, at), at, list[str]()
        while len(answers) < wanted and at - start < quota and at < end:
            answers += of.made[at]
            at += 1
        shown.append("".join(f"{a} " for a in answers) + f"| {at} {'cut' if at < end else 'exhausted'}")
    return shown, free, at - begin


# 1 ------------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 500


def some_pages(rng: random.Random, many: int) -> list[str]:
    return [f"p{rng.randrange(1, 4)},{rng.randrange(1, 12)}" if rng.randrange(4) else "p9999,9999" for _ in range(many)]


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(51)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    long = [of for of in searches if len(of.made) > 9]
    work = set[tuple[str, str]]()
    seen = dict.fromkeys(("unfunded", "declined", "there", "other query", "damaged", "no such number", "no slot", "out of input", "out of commands", "out of room", "withheld", "out of pages",
                          "a page after a failed desk", "no page anywhere", "all pages with just enough", "one declined with one less", "all pages with just the number"), 0)
    for _ in range(CALLERS):
        of, store = rng.choice(long), rng.choice("lc")
        end = len(of.made)
        at = rng.randrange(1, end + 1)
        text, pages = of.text(at), some_pages(rng, rng.randrange(1, 5))
        shown, free, new = suffix(of, at, pages)
        commands = [Open(of, text, store=store), Tell(0, f"w{at}"), *(Tell(0, page) for page in pages)]
        # Just what the theorem asks for, with no unit too many, but the room, whose premise isn't the least.
        just = Limits(at + free, new and sum(int(page.split(",")[1]) for page in pages), HUGE, len(text), 1, len(commands))
        exact, less, only = said(p.DECLINING, just, commands), said(p.DECLINING, replace(just, credit=just.credit - 1), commands), said(p.KEEPING, replace(just, credit=at), commands)
        if pages_of(exact) != shown or (exact.replayed, exact.new, exact.read, exact.declined) != (at, new, len(text), 0):
            fail(f"with {just}: {exact.people}")
        if less.declined != 1 or pages_of(less) != shown[:len(pages_of(less))] or pages_of(only) != shown:
            fail(f"with one less than {just}: {less.people}")
        seen["all pages with just enough"] += 1
        seen["one declined with one less"] += 1
        seen["all pages with just the number"] += 1
        need = len(exact.output)
        begun = len(p.expected(p.DECLINING, replace(just, most=rng.randrange(1, len(commands))), commands).output)          # room for so much, and hardly for a notice
        budgets = [just, replace(just, credit=just.credit - 1), replace(just, credit=at), replace(just, credit=at - 1), replace(just, credit=rng.randrange(at)), replace(just, slots=0), replace(just, symbols=len(text) - 1),
                   replace(just, most=rng.randrange(len(commands))), replace(just, room=need), replace(just, room=rng.randrange(need + 60)), replace(just, room=begun + rng.randrange(2)), replace(just, allowance=rng.randrange(new + 1)), Limits()]
        other = rng.choice([x for x in searches if x.query != of.query])
        wrong = [Open(other, text, store=store), Open(of, of.text(end + rng.randrange(1, 4)), store=store), Open(of, text.replace(".", "1.", 1) if rng.random() < 0.5 else text[:-2] + ("1." if text[-2] != "1" else "2."), store=store)]
        for asked, offered in ((commands, rng.sample(budgets, rng.randrange(1, 5))), (commands, [just]), (commands, [replace(just, credit=just.credit - 1), just]), (commands, [replace(just, credit=at)]), (commands, [replace(just, credit=at - 1), just])) + \
                tuple(([x, *([Tell(0, f"w{end + 9}")] if n == 1 else commands[1:2]), *commands[2:]], [rng.choice(budgets[:4]), Limits()]) for n, x in enumerate(wrong)):
            for bare, people, _, model in WAYS.values():
                told = tries(model, offered, asked)
                work |= {(request(bare, offered, asked), "".join(t.output + "\n" for t in told)), (request(people, offered, asked), "".join(t.people + "\n" for t in told))}
                if asked[0] is not commands[0] and any(map(pages_of, told)):
                    fail(f"the model sends pages of a wrong text: {told[-1].people}")
                spent = [sum(f(t) for t in told) for f in (lambda t: t.replayed, lambda t: t.new, lambda t: t.read, lambda t: len(t.output))]
                if any(x > sum(f(q) for q in offered) for x, f in zip(spent, (lambda q: q.credit, lambda q: q.allowance, lambda q: q.symbols, lambda q: q.room), strict=True)):
                    fail("the model exceeds the sum of the budgets")
                for word in seen:
                    seen[word] += any(line.startswith(word) for t in told for line in t.lines)
                seen["a page after a failed desk"] += len(told) > 1 and bool(pages_of(told[-1]))
                seen["no page anywhere"] += not pages_of(told[-1])

    def compare(item: tuple[str, str]) -> None:
        if (printed := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {printed!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, sorted(work)))
    if min(seen.values()) < 20:
        fail(f"the callers hardly reach some case: {seen}")
    print(f"callers: {len(work)} runs printed what is expected; runs that show each case: {seen}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def chains(program: Path, saved: Path, print_: int) -> None:
    """Every desk of a chain takes the text from the last frame of the one before. Its credit is small, and grows only when the caller says so."""
    rng, desks, kinds, whole = random.Random(52), 0, dict.fromkeys(("unfunded", "declined", "sent"), 0), 0
    for (query, first), store, _ in product(product(i.QUERIES[2:], (0, 3)), "lc", range(3)):
        of = i.search(saved, print_, query, first)
        end, text, answers, credit, spent, granted = len(of.made), of.text(0), list[str](), rng.randrange(1, 6), [0, 0, 0], [0, 0, 0]
        while True:
            at = int(text.split(".")[-3])
            size = rng.randrange(1, 6)
            commands = [Open(of, text, store=store), Tell(0, "w9999"), *[Tell(0, f"p99,{size}")] * rng.randrange(1, 5), Text(0)]
            offered = rng.randrange(at) if at and rng.random() < 0.15 else credit                # some desks have less than the text needs
            limits = Limits(offered, 99, 999, 200, 1, len(commands) - 1)                          # one command less than the caller has: so the last frame comes
            lines = [line.rsplit(" | ", 3) for line in v.ran(program, [request("b", [limits], commands)]).splitlines()]
            desks += 1
            for column in range(3):
                spent[column] += sum(int(line[column + 1]) for line in lines)
                granted[column] += (offered, 99, 200)[column]
            for shown, *_ in lines:
                if shown.endswith((" cut", " exhausted")):
                    answers += shown.split("|")[0].split()
                    kinds["sent"] += 1
                for word in ("unfunded", "declined"):
                    kinds[word] += shown.startswith(word)
            if any(shown.endswith(" exhausted") for shown, *_ in lines):
                break
            frames = [shown.split()[2] for shown, *_ in lines if shown.startswith("end 0 ")]
            if (offered < at) != (not frames):
                fail(f"with a credit of {offered} at {at}: {lines}")
            if frames:
                if not any(shown.endswith(" cut") for shown, *_ in lines) and frames != [text]:
                    fail(f"the last frame changed without a page: {text}, {frames}")
                text = frames[0]
            if not any(shown.endswith(" cut") for shown, *_ in lines):
                credit += rng.randrange(1, 1 + end // 3)                    # a new desk with more. The desk itself never does so
        if answers != [a for made in of.made for a in made]:
            fail(f"{query} from {first}: the chain gives {answers}")
        if any(s > g for s, g in zip(spent, granted)) or spent[1] != end:
            fail(f"charged {spent} of {granted}, for a search of {end}")
        whole += 1
    if min(kinds.values()) < 100:
        fail(f"some case is rare: {kinds}")
    print(f"chains: {whole} searches went from desk to desk by their last frames, {desks} desks in all, and gave all answers, each once, with each transition new just once; {kinds}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    print("desks, and their credits | replayed | new | transitions that GHC counted")
    for at, store in product((end // 4, end // 2), "lc"):
        pages = ["p99,7"] * 3 + ["p9999,9999"]
        free = suffix(of, at, pages)[1]
        commands = [Open(of, of.text(at), store=store), Tell(0, f"w{at}"), *(Tell(0, page) for page in pages)]
        for credits in ((at - 1,), (at,), (at + free - 1,), (at + free,), (at - 1, at, at + free)):
            budgets = [Limits(credit) for credit in credits]
            told = tries(p.DECLINING, budgets, commands)
            text, made = b.profiled(program, request("d", budgets, commands))
            replayed, new = sum(t.replayed for t in told), sum(t.new for t in told)
            if text != "".join(t.output + "\n" for t in told) or made - sum(t.requests for t in told) != replayed + new:
                fail(f"at {at}, {credits}: {made} transitions with {sum(t.requests for t in told)} calls; expected {replayed} and {new}")
            print(f"{at}, {store}, {' '.join(map(str, credits))} | {replayed} | {new} | {made - sum(t.requests for t in told)}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def loads(of: "i.Search", store: str, T: int) -> dict[str, str]:            # type: ignore[name-defined]
    zero, text, to_there, large = Open(of, of.text(0), store=store), Open(of, of.text(T), store=store), Tell(0, f"p99999,{T}"), Tell(0, "p99999,50000")
    replay, free = Tell(0, f"w{T}"), Limits(0)
    return {"one desk that never stops": request("d", [replace(free, credit=T)], [zero, to_there, large]),
            "the first desk, whose second page is declined, with its last frame": request("b", [replace(free, credit=T - 1, most=3)], [zero, to_there, large, Text(0)]),
            "a second desk with T": request("d", [replace(free, credit=T)], [text, replay, large]),
            "a second desk with 2 T": request("d", [replace(free, credit=2 * T)], [text, replay, large]),
            "a second desk with T that keeps the old search": request("k", [replace(free, credit=T)], [text, replay, large]),
            "a second desk with T - 1": request("d", [replace(free, credit=T - 1)], [text, replay, large]),
            "desks with T - 1, T and 2 T": request("d", [replace(free, credit=credit) for credit in (T - 1, T, 2 * T)], [text, replay, large])}


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, T = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")             # the model isn't run here
    asked = {(name, what): line for store, name in (("l", "lists"), ("c", "compressed")) for what, line in loads(of, store, T).items()}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, str], float](), dict[tuple[str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for name in ("lists", "compressed"):
        page = {what: [frame for frame in k.heard(outputs[name, what].splitlines()[-1]) if frame[0] == "2"][-1:] for what in loads(of, "l", T) if not what.startswith("the first")}
        whole = page["one desk that never stops"]
        if not whole or any(page[what] != whole for what in ("a second desk with 2 T", "a second desk with T that keeps the old search", "desks with T - 1, T and 2 T")) or page["a second desk with T"] or page["a second desk with T - 1"]:
            fail(f"{name}: the page isn't that of the search that never stops")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"T is {T}, and the page after it has 50,000 transitions; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], p.FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA32M/Right", "CA32M/Steps", "CA32M/Controls", "CA31M/Right", "CA30S/Right", "CA30M/Right", "CA29K/Right")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca32m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca32m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        chains(program, saved, print_)
        callers(program, saved, print_)
        counts(b.build(root, "ca32m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
