#!/usr/bin/env python3
"""Step CA30A: the certified client as a caller has it, compiled and compared with an account in Python (doc/reports/REPORT-CA30A.md).
Run by hand; the study's check covers the Agda sources and agda/test/refused/CA30A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30a/run.py check'    the replies, against the account and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30a/run.py record'   the same, but write agda/ca30a/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30a/run.py fault'    wrong clients; the comparison must see them

The account knows the parcel's three draws and its price, and nothing of the generator, the solver or the certificate. Needs `agda` of
the study's pin and works on copies. Times are step CA28O's: the functions are the same ones.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30a" / "recorded.txt"
MALFORMED: Final = ("c", "c 1 1 1 1 1", "c 1 1 1 1 1 1 1", "x 1 1 1 1 1 1", "c3 1 1 0 0 1 1", "c00 1 1 0 0 1 1", "c0 1 1 1 0 1 1", "i1 1 1 0 0 1 1", "c 1 x 1 1 1 1")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30a: {message}")


@dataclass(frozen=True)
class Parcel:
    price: int
    draws: tuple[int, int, int]                          # at most so many red, blue and double stamps
    preset: str = ""                                     # a digit for each key: open, take this number, go on to the next one

    def text(self, way: str, budget: int, fuel: int) -> str:
        return f"{way}{self.preset} {self.price} {' '.join(map(str, self.draws))} {budget} {fuel}"


@cache
def reply(q: Parcel, fuel: int) -> str:
    """Depth first, the greatest number first. The source takes the price away when all stamps are counted, so each way asks for all draws."""
    found: list[tuple[int, int]] = []
    cut = False
    preset = q.preset or "0" * sum(q.draws)
    start = (0, q.draws[0], sum(q.draws[:2]))

    def draw(n: int, owed: int, taken: tuple[int, ...], fuel: int) -> None:
        if n == 3:
            if owed == 0:
                found.append((taken[0] + taken[1], taken[2]))
            return
        number(n, q.draws[n], owed, taken, fuel)

    def number(n: int, value: int, owed: int, taken: tuple[int, ...], fuel: int) -> None:
        """`value` or, by the next key, a smaller one."""
        nonlocal cut
        def this(fuel: int) -> None:
            draw(n + 1, owed - value * (2 if n == 2 else 1), (*taken, value), fuel)
        if value == 0:
            return this(fuel)
        match preset[start[n] + q.draws[n] - value]:
            case "1":
                this(fuel)
            case "2":
                number(n, value - 1, owed, taken, fuel)
            case _ if fuel == 0:
                cut = True
            case _:
                this(fuel - 1)
                number(n, value - 1, owed, taken, fuel - 1)
    draw(0, q.price, (), fuel)
    return ("c" if cut else "e") + "".join(f" ({x},{y})" for x, y in found)


def parcels() -> Iterator[Parcel]:
    for a, b, c in product(range(4), range(3), range(3)):
        yield from (Parcel(t, (a, b, c)) for t in range(a + b + 2 * c + 2))


def preset_parcels() -> Iterator[Parcel]:
    """Every choice of decisions for some small ones."""
    for draws in ((1, 1, 1), (2, 1, 1), (3, 0, 1), (0, 2, 0), (1, 0, 2)):
        for t, digits in product(range(sum(draws) + draws[2] + 2), product("012", repeat=sum(draws))):
            yield Parcel(t, draws, "".join(digits))


BUDGETS: Final = (0, 1, 20)
Asked = tuple[Parcel, str, int, int]


def grid() -> list[Asked]:
    return [(q, way, k, fuel) for q in (*parcels(), *preset_parcels()) for k in BUDGETS for fuel in range(sum(q.draws) + 2) for way in ("co" if q.preset else "cino")]


def answers(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests), capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the program stopped: {done.stderr}")
    if len(lines := done.stdout.splitlines()) != len(requests):
        fail(f"{len(requests)} requests, {len(lines)} lines")
    return lines


def differing(program: Path) -> list[tuple[Asked, str]]:
    asked = grid()
    return [(one, got) for one, got in zip(asked, answers(program, [q.text(way, k, m) for q, way, k, m in asked]), strict=True) if got != reply(one[0], one[3])]


def compared(program: Path) -> Iterator[str]:
    if bad := differing(program):
        (q, way, k, m), got = bad[0]
        fail(f"{len(bad)} replies differ, the first for {q.text(way, k, m)}: {got!r}, expected {reply(q, m)!r}")
    if answered := [line for line in answers(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    asked = grid()
    yield f"compared: {len(asked)} requests; {len(MALFORMED)} malformed requests refused"
    yield "requests to | fresh | after decisions"
    ways = Counter((way, bool(q.preset)) for q, way, _, _ in asked)
    for way, name in {"c": "CA19F.Certified", "i": "CA19F.Client", "n": "CA19F.Improved", "o": "the ordinary search"}.items():
        yield f"{name} | {ways[way, False]} | {ways[way, True] or 'none, it takes none'}"
    kinds: dict[str, Counter[bool]] = {name: Counter() for name in ("all", "cut", "exhausted", "zero fuel, exhausted", "zero fuel, cut", "a reply that comes again", "answers, and cut")}
    for q, way, _, m in asked:
        if way == "c":
            r, set_ = reply(q, m), bool(q.preset)
            pairs = r.split()[1:]
            for name, holds in {"all": True, "cut": r[0] == "c", "exhausted": r[0] == "e", "zero fuel, exhausted": m == 0 and r[0] == "e", "zero fuel, cut": m == 0 and r[0] == "c",
                                "a reply that comes again": len(set(pairs)) < len(pairs), "answers, and cut": bool(pairs) and r[0] == "c"}.items():
                kinds[name][set_] += holds
    yield "of the certified requests | fresh | after decisions"
    yield from (f"{name} | {count[False]} | {count[True]}" for name, count in kinds.items())


# ---------------------------------------------------------------------------------------------------------------------
# Wrong clients. Only definitions are changed; the laws are left out, because Agda refuses each of these with them.

FAULTS: Final = (
    ("an open status is told as exhausted", "CA28O/Use", "told (unknown _) = cut", "told (unknown _) = exhausted"),
    ("the decisions aren't taken", "CA28O/Chains", "ask-chain-after k m δ = ask-certified-after k m o s γ δ (chain-after δ)", "ask-chain-after k m δ = ask-chain k m"),
    ("one unit of fuel less", "CA28O/Use", "one-search = quick-one k m both-indexes the-sum's", "one-search = quick-one k (less m) both-indexes the-sum's\n    where\n    less : Nat → Nat\n    less zero    = zero\n    less (suc m) = m"),
    ("the caller swaps two arguments", "CA30A/Caller", "ask-stamps = ask-chain stamps-offer s (arguments t a b c) (arguments-drawn t a b c) (stamps-chain s t a b c) k m",
     "ask-stamps = ask-chain stamps-offer s (arguments t a c b) (arguments-drawn t a c b) (stamps-chain s t a c b) k m"),
)


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca30a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))


def compiled(root: Path) -> Path | None:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca30a", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        return None
    return root / "out" / "Main"


def without_laws(root: Path) -> None:
    """The façade without its two laws, and the caller without its two corollaries."""
    facade, caller = root / "clients/CA19F/Certified.agda", root / "clients/CA30A/Caller.agda"
    line, corollaries = "open import CA28O.ChainsRight public using (chain-right; chain-after-right)\n", "-- 5. What the caller knows"
    if facade.read_text().count(line) != 1 or caller.read_text().count(corollaries) != 1:
        fail("the laws aren't where they were")
    facade.write_text(facade.read_text().replace(line, ""))
    caller.write_text(caller.read_text().split(corollaries)[0])


def faults() -> None:
    with tempfile.TemporaryDirectory() as name:
        plain = Path(name) / "plain"
        copy(plain)
        without_laws(plain)
        program = compiled(plain) or fail("the driver is not compiled")

        def one(n: int) -> str:
            what, file, part, instead = FAULTS[n]
            root = Path(name) / str(n)
            shutil.copytree(plain, root)
            module = root / "clients" / f"{file}.agda"
            if module.read_text().count(part) != 1:
                fail(f"{file} doesn't have this once: {part}")
            module.write_text(module.read_text().replace(part, instead))
            path = compiled(root) or fail(f"not compiled: {what}")
            bad = differing(path)
            return f"{what} | {len(bad)}" + (f" | {bad[0][0][0].text(*bad[0][0][1:])}" if bad else " | NOT SEEN")
        print(f"nothing is changed | {len(differing(program))}", flush=True)
        with ThreadPoolExecutor(3) as pool:
            for line in pool.map(one, range(len(FAULTS))):
                print(line, flush=True)


def main() -> None:
    match sys.argv[1:]:
        case ["fault"]:
            faults()
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                copy(Path(name))
                report = "\n".join(compared(compiled(Path(name)) or fail("the driver is not compiled"))) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
