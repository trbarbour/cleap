#!/usr/bin/env python3
"""Step M137: is the finder asked, and what are its rows: as step LU2 reads them, and without counting a number. PROTOCOL.md says what counts.

    measure.py DIR cases      the large inputs, five rounds, a new process for each case; DIR/cases.tsv
    measure.py DIR client     the 216 client requests, five rounds; DIR/client.tsv
    measure.py DIR summary    what came of it

It needs `lake build` here and in scripts/m33 (`M33` and `m33`), and LEAN_PATH from `lake env`. Nothing else may run meanwhile."""
import resource
import sys
from collections import Counter, defaultdict
from importlib import util
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)

ROUNDS = 5
BIG = "(.ofNat (10 ^ 30))"
ANY = ".any"


def term(input: str, body: str, ask: str = ANY, alone: str = "true") -> tuple[str, str]:
    return "m137_term", f"({alone}, {input}, {body}, {ask})"


def request(lo: str, z: str) -> tuple[str, str]:  # the last input stands first
    return "m137_look", f"M91.sum.replyAny (Cleap.Bridge.NegTable.Request.any (.cons {z} (.cons {lo} .nil))) M91.sum.run"


def two(x: str, y: str) -> str:
    return f".cons {x} (.cons {y} .nil)"


CASES: dict[str, tuple[str, str]] = {
    "unread 3": request("(.ofNat 2)", "(.ofNat 3)"),
    "unread 300": request("(.ofNat 2)", "(.ofNat 300)"),
    "unread 3000": request("(.ofNat 2)", "(.ofNat 3000)"),
    "unread 10^30": request("(.ofNat 2)", BIG),
    "read 300": request("(.ofNat 300)", "(.ofNat 3)"),
    "read 3000": request("(.ofNat 3000)", "(.ofNat 3)"),
    "read 10^30": request(BIG, "(.ofNat 3)"),
    "unread, 300 successors": request("(.ofNat 2)", "(M137.up 300)"),
    "unread, 3000 successors": request("(.ofNat 2)", "(M137.up 3000)"),
    "read, 300 successors": request("(M137.up 300)", "(.ofNat 3)"),
    "read, 3000 successors": request("(M137.up 3000)", "(.ofNat 3)"),
    "pair (3, unknown)": term(two("(.ofNat 3)", "(.pair (.ofNat 3) .bot)"), "M137.beside"),
    "pair (10^30, unknown)": term(two("(.ofNat 3)", f"(.pair {BIG} .bot)"), "M137.beside"),
    "pair (10^30, succ unknown)": term(two("(.ofNat 3)", f"(.pair {BIG} (.succ .bot))"), "M137.beside"),
    "pair (10^30, 10^30)": term(two("(.ofNat 3)", f"(.pair {BIG} {BIG})"), "M137.beside"),
    "an answer supplied, 3": term(two("(.ofNat 3)", "(.ofNat 3)"), "M137.above", alone="false"),
    "an answer supplied, 10^30": term(two(BIG, BIG), "M137.above", alone="false"),
    "a choice, 3": term(two("(.ofNat 3)", "(.ofNat 3)"), "M137.either"),
    "a choice, 3000": term(two("(.ofNat 3000)", "(.ofNat 3000)"), "M137.either"),
    "a choice, 10^30": term(two(BIG, BIG), "M137.either"),
    # Held out: no test and no trial had them.
    "held out: value 10^30, read 10^30": term(two(BIG, "(.ofNat 3)"), "M137.above", f"(.value {BIG} (Cleap.Source.Total.ofNat _))"),
    "held out: value 3000, read 3": term(two("(.ofNat 3)", "(.ofNat 3)"), "M137.above", "(.value (.ofNat 3000) (Cleap.Source.Total.ofNat _))"),
    "held out: succ 10^1000, both": request("(.succ (.ofNat (10 ^ 1000)))", "(.succ (.ofNat (10 ^ 1000)))"),
    "held out: 25 above 10^30, unread": request("(.ofNat 2)", "(" + ".succ (" * 25 + BIG + ")" * 25 + ")"),
    "held out, third way: 10^30, both": request(BIG, BIG),
    "held out, third way: 3000, a choice last": term(two("(.ofNat 3000)", "(.ofNat 3000)"), "(.let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.choice (.var .here) .nzero)) : Cleap.Source.Tm [.nat, .nat] .nat)"),
}


class Row(NamedTuple):
    key: str
    old: str
    new: str
    rows: str
    apart: float
    old_test: float
    new_test: float
    old_rows: float
    new_rows: float
    old_both: float
    new_both: float
    know: float
    known: str


def rows(file: Path) -> dict[str, list[Row]]:
    made: dict[str, list[Row]] = defaultdict(list)
    for x in file.read_text().splitlines():
        _, key, old, new, same, *times, known = x.split("\t")
        a, b, c, d, e, g, h, w = (int(t) / 1000 for t in times)
        made[key].append(Row(key, old, new, same, a, b, c, d, e, g, h, w, known))
    return made


def looks(out: Path, text: str) -> list[str]:
    r = m65.lean(out, text, 600)
    assert r.code == 0, r.out[-3000:]
    return [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("LOOK\t")]


def cases(out: Path) -> None:
    with (out / "cases.tsv").open("w") as f:
        for key, (command, rest) in CASES.items():
            made = looks(out, "import Looks\nimport Client\n" + "".join(f'{command} {i} "{key}" {rest}\n' for i in range(ROUNDS)))
            assert len(made) == ROUNDS, key
            print(*made, sep="\n", file=f, flush=True)


def client(out: Path) -> None:
    with (out / "client.tsv").open("w") as f:
        for i in range(ROUNDS):
            made = looks(out, "import Looks\nimport Client\n" + "\n".join(m65.sections(f"m137_look {i}")) + "\n")
            assert len(made) == 216
            print(*made, sep="\n", file=f, flush=True)


def spread(name: str, ts: list[float]) -> str:
    s = sorted(ts)
    return f"{name}: median {median(s):.1f}, 95 in 100 under {s[int(0.95 * len(s))]:.1f}, most {s[-1]:.1f} ms"


def summary(out: Path) -> None:
    print("cases, milliseconds at the median (longest): test as it is, new test; rows as they are, new rows; both together as it is, new, from the term read once")
    for key, v in rows(out / "cases.tsv").items():
        cell = [f"{median(getattr(r, f) for r in v):8.1f} ({max(getattr(r, f) for r in v):.1f})" for f in ("old_test", "new_test", "old_rows", "new_rows", "old_both", "new_both", "know")]
        print(f"  {key:36} {'/'.join(sorted({r.old for r in v})):8} {'/'.join(sorted({r.new for r in v})):10} {cell[0]:>18} {cell[1]:>16}   {'/'.join(sorted({r.rows for r in v})):8} {cell[2]:>18} {cell[3]:>16}   {cell[4]:>18} {cell[5]:>16} {cell[6]:>16} {v[0].known if v[0].known != 'read' else ''}")
    made = rows(out / "client.tsv")
    print(f"\nclient requests: {len(made)}, {sum(map(len, made.values()))} runs")
    print("verdicts, as it is and new:", dict(Counter((v[0].old, v[0].new) for v in made.values())), "rows:", dict(Counter(r.rows for v in made.values() for r in v)))
    middle = {f: {k: median(getattr(r, f) for r in v) for k, v in made.items()} for f in ("apart", "old_test", "new_test", "old_rows", "new_rows", "old_both", "new_both", "know")}
    print(spread("to take the request apart", list(middle["apart"].values())))
    for verdict in sorted({v[0].new for v in made.values()}):
        ks = [k for k, v in made.items() if v[0].new == verdict]
        print(f"{verdict}: {len(ks)}")
        for name, f in (("test as it is", "old_test"), ("new test", "new_test"), ("rows as they are", "old_rows"), ("new rows", "new_rows"), ("both as they are", "old_both"), ("both new", "new_both"), ("from the term read once", "know")):
            if f.endswith("test") or f == "know" or verdict == "asked":
                print("  " + spread(name, [middle[f][k] for k in ks]))
    for what, old, new in (("test", "old_test", "new_test"), ("rows", "old_rows", "new_rows"), ("both", "old_both", "new_both"), ("read once", "old_both", "know")):
        lost = sorted(((middle[new][k] - middle[old][k], k) for k in made if what != "rows" or made[k][0].new == "asked"), reverse=True)
        print(f"{what}: slower in {sum(d > 0 for d, _ in lost)} of {len(lost)}; more than 5 ms slower: {sum(d > 5 for d, _ in lost)}; more than 100 ms slower: {sum(d > 100 for d, _ in lost)}")
        for d, k in lost[:4] + lost[-3:]:
            print(f"  {d:+8.1f} ms  {middle[old][k]:8.1f} -> {middle[new][k]:8.1f}  {k}")


if __name__ == "__main__":
    here = Path(sys.argv[1]).resolve()
    here.mkdir(parents=True, exist_ok=True)
    match sys.argv[2:]:
        case ["cases"]:
            cases(here)
        case ["client"]:
            client(here)
        case ["summary"]:
            summary(here)
            sys.exit()
        case _:
            sys.exit(__doc__)
    with (here / "memory.tsv").open("a") as f:
        print(sys.argv[2], resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, sep="\t", file=f)
