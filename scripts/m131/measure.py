#!/usr/bin/env python3
"""Step M131: `#logic_neg_show` as it is, and by three ways: step M103's proof, else step M115's mix, else the test. PROTOCOL.md says what counts.

    measure.py DIR routes     the way of each of the 216 client requests, against the prediction; DIR/routes.tsv
    measure.py DIR cases      the large cases both ways in turned order, a new process for each request, three rounds; DIR/cases.tsv
    measure.py DIR client     the 216 client requests both ways, two rounds; DIR/client.tsv
    measure.py DIR KEY…       eight more rounds of these requests; DIR/repeats.tsv
    measure.py DIR null       twelve more rounds of the three requests in UNCLEAR, each time the command against itself and against the three ways; DIR/null.tsv
    measure.py DIR summary    what came of it, and which requests to repeat

It needs `lake build` here and in scripts/m33 (`M33` and `m33`), and LEAN_PATH from `lake env`. Nothing else may run meanwhile. Each run adds the largest resident size of its processes so far to DIR/memory.tsv."""
import resource
import sys
from collections import Counter, defaultdict
from importlib import util
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m115measure", HERE.parent / "m115" / "measure.py")
assert spec and spec.loader
m115 = util.module_from_spec(spec)
sys.modules["m115measure"] = m115  # its NamedTuple looks itself up there
spec.loader.exec_module(m115)

BIG = m115.BIG
MISSED = "300 as successors, 10^30; value"
PREDICTED = {"proof": 208, "mix": 6, "test": 2}
# Slower in step M115, and the two exceptions with which step M103 was accepted.
WATCHED = ["Bridge.M15Client.pinnedBy(1) 1", "Bridge.M9Client.under(100, 200) 49", "Bridge.M21Client.priced(2, 3) 3", "Bridge.M13Client.round3H() 5"]

# More than 100 ms slower after ten runs, and slower in at least seven of them, though the proof settles them.
UNCLEAR = ["Bridge.M9Client.nested(13, 12) any", "Bridge.M13Client.round3H() any", "Bridge.M13Client.round3() any"]


def requests() -> list[tuple[str, str]]:
    made: list[tuple[str, str]] = []
    for name, lo, z, least in m115.CASES:
        env = f"(.cons {z} (.cons {lo} .nil))"  # the last input stands first
        made.append((f"{name}; any", f"M91.sum.replyAny (Cleap.Bridge.NegTable.Request.any {env}) M91.sum.run"))
        made.append((f"{name}; value", f"M91.sum.reply (Cleap.Bridge.NegTable.Request.value {env} (.ofNat {least})) M91.sum.run"))
    for name, pair in (("(⊥, 10^30)", f".bot {BIG}"), ("(10^30, ⊥)", f"{BIG} .bot"), ("(succ 0, 10^30)", f"(.succ .nzero) {BIG}"), ("(0, 10^30)", f"(.ofNat 0) {BIG}")):
        made.append((f"held out: qa {name}", f"Cleap.Bridge.G4Tutorial.qa.reply (.make (.pair {pair}) (.pair (.ofNat 0) (.ofNat 7))) Cleap.Bridge.R1Client.round1"))
    return made


def memory(out: Path, what: str) -> None:
    with (out / "memory.tsv").open("a") as f:
        print(what, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, sep="\t", file=f)


def lines(text: str, tag: str) -> list[str]:
    return [x.split("\t", 1)[1] for x in text.splitlines() if x.startswith(tag + "\t")]


def routes(out: Path) -> None:
    large = "".join(f'm131_route "{k}" {a}\n' for k, a in requests())
    r = m115.m65.lean(out, "import Composed\nimport Client\n" + large + "\n".join(m115.m65.sections("m131_route")) + "\n", 600)
    assert r.code == 0, r.out[-3000:]
    made = lines(r.out, "ROUTE")
    assert len(made) == 216 + len(requests())
    (out / "routes.tsv").write_text("\n".join(made) + "\n")


def cases(out: Path) -> None:
    with (out / "cases.tsv").open("w") as f:
        for key, answer in requests():
            rounds = 10 if key == MISSED else 3
            r = m115.m65.lean(out, "import Composed\nimport Client\n" + "".join(f'm131_both {i} "{key}" {answer}\n' for i in range(rounds)), 120)
            made = m115.runs(r.out)
            assert r.code == 0 and len(made) == rounds, (key, r.out[-2000:])
            print(*made, sep="\n", file=f, flush=True)


def client(out: Path, name: str, rounds: int, only: list[str]) -> None:
    with (out / name).open("w") as f:
        for i in range(rounds):
            r = m115.m65.lean(out, "import Composed\nimport Client\n" + "\n".join(m115.m65.sections(f"m131_both {i}", only or None)) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            made = m115.runs(r.out)
            assert len(made) == (len(only) if only else 216)
            print(*made, sep="\n", file=f, flush=True)


def null(out: Path) -> None:
    with (out / "null.tsv").open("w") as f:
        for i in range(12):
            # Half of the rounds begin with the null comparison.
            commands = [f"m131_null {i}", f"m131_both {i}"][:: 1 if i // 2 % 2 == 0 else -1]
            text = "\n".join(s for c in commands for s in m115.m65.sections(c, UNCLEAR))
            r = m115.m65.lean(out, f"import Composed\nimport Client\n{text}\n", 3600)
            made = m115.runs(r.out)
            assert r.code == 0 and len(made) == 2 * len(UNCLEAR), r.out[-3000:]
            for j, x in enumerate(made):
                n, key, rest = x.split("\t", 2)
                print(n, f"{'itself' if commands[j // len(UNCLEAR)].startswith('m131_null') else 'three ways'}: {key}", rest, sep="\t", file=f, flush=True)


def summary(out: Path) -> None:
    large = {k for k, _ in requests()}
    way: dict[str, str] = {}
    kinds: Counter[tuple[str, str]] = Counter()
    look: dict[str, list[tuple[int, int]]] = defaultdict(list)
    for x in (out / "routes.tsv").read_text().splitlines():
        key, route, *rest = x.split("\t")
        inputs, _, pairs, unknowns, others, settle, mix = map(int, rest)
        way[key] = route
        if key in large:
            continue
        kind = "no input" if inputs == 0 else "a pair, " + ("with an unknown" if unknowns else "all numbers") if pairs else "an unknown" if unknowns else "another tested input" if others else "all numbers"
        kinds[route, kind] += 1
        look[route].append((settle, mix))
    count = Counter(r for k, r in way.items() if k not in large)
    print("ways of the client requests:", dict(count), "as predicted" if count == PREDICTED else f"NOT as predicted, {PREDICTED}")
    for (route, kind), n in sorted(kinds.items()):
        print(f"  {route}: {kind}: {n}")
    for route, ts in sorted(look.items()):
        print(f"to look for the proof and for the mix, {route}: at the median {median(a for a, _ in ts) / 1000:.2f} and {median(b for _, b in ts) / 1000:.2f} ms, most {max(a for a, _ in ts) / 1000:.2f} and {max(b for _, b in ts) / 1000:.2f} ms")

    made: dict[str, list[m115.Row]] = defaultdict(list)
    for r in m115.rows(out / "cases.tsv"):
        made[r.key].append(r)
    print(f"\ncases: {len(made)} requests, {sum(map(len, made.values()))} pairs; milliseconds as it is and by the three ways (median, longest)")
    for k, v in made.items():
        ends = ["gives up" if any(getattr(r, s).startswith("FAILED") for r in v) else "" for s in ("before", "after")]
        print(f"{median(r.old for r in v):7.0f} {max(r.old for r in v):7.0f} {ends[0]:8} {median(r.new for r in v):7.0f} {max(r.new for r in v):7.0f} {ends[1]:8} {way[k]:5}  {k}: {v[0].after[:50]}")

    made = defaultdict(list)
    first = m115.rows(out / "client.tsv")
    for r in first + m115.rows(out / "repeats.tsv"):
        made[r.key].append(r)
    if not made:
        return
    old, new = ({k: median(getattr(r, side) for r in v) for k, v in made.items()} for side in ("old", "new"))
    print(f"\nclient requests: {len(made)}, {sum(map(len, made.values()))} pairs; stopped: {sum(r.before.startswith('FAILED') or r.after.startswith('FAILED') for v in made.values() for r in v)}")
    for name, t in (("as it is", old), ("by the three ways", new)):
        s = sorted(t.values())
        print(f"{name}: all {sum(s) / 1000:.1f} s, median {median(s):.0f} ms, 95 in 100 under {s[int(0.95 * len(s))] / 1000:.1f} s, longest {s[-1] / 1000:.1f} s")
    for route in PREDICTED:
        ks = [k for k in made if way[k] == route]
        d = sorted(new[k] - old[k] for k in ks)
        beats = [(sum(r.old_beats for r in made[k]), sum(r.new_beats for r in made[k])) for k in ks]
        print(f"{route}: {len(ks)} requests, {sum(old[k] for k in ks) / 1000:.2f} -> {sum(new[k] for k in ks) / 1000:.2f} s; difference at the median {median(d):+.1f} ms, from {d[0]:+.1f} to {d[-1]:+.1f}; "
              f"heartbeats {sum(a for a, _ in beats)} -> {sum(b for _, b in beats)}, at most {max(b / a - 1 for a, b in beats):+.3%}")
    lost = sorted(((new[k] - old[k], k) for k in made), reverse=True)
    for d, k in lost[:8] + lost[-5:] + [(new[k] - old[k], k) for k in made if way[k] != "proof" or k in WATCHED]:
        print(f"{d:+9.1f} ms  {old[k]:9.1f} -> {new[k]:9.1f}  {way[k]:5} {len(made[k]):2} pairs  heartbeats {made[k][0].old_beats} -> {made[k][0].new_beats}  {k}")
    print("more than 100 ms slower:", *(f"{k} ({len(made[k])} pairs)" for d, k in lost if d > 100))
    again = {k for d, k in lost if (d > 100 or d > 0.05 * old[k]) and len(made[k]) == 2} | {k for k in WATCHED if len(made[k]) == 2}
    made = defaultdict(list)
    for r in m115.rows(out / "null.tsv"):
        made[r.key].append(r)
    for k, v in sorted(made.items()):
        print(f"the command against {k}: {median(r.old for r in v):.0f} -> {median(r.new for r in v):.0f} ms, at the median of the pairs {median(r.new - r.old for r in v):+.0f}, slower in {sum(r.new > r.old for r in v)} of {len(v)}")
    print("to repeat:", *sorted(again), sep="\n")


if __name__ == "__main__":
    here = Path(sys.argv[1]).resolve()
    here.mkdir(parents=True, exist_ok=True)
    match sys.argv[2:]:
        case ["routes"]:
            routes(here)
        case ["cases"]:
            cases(here)
        case ["client"]:
            client(here, "client.tsv", 2, [])
        case ["null"]:
            null(here)
        case ["summary"]:
            summary(here)
            sys.exit()
        case keys:
            assert keys, __doc__
            client(here, "repeats.tsv", 8, keys)
    memory(here, " ".join(sys.argv[2:3]) if len(sys.argv) == 3 and sys.argv[2] in ("routes", "cases", "client", "null") else "repeats")
