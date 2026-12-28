#!/usr/bin/env python3
"""Step M165: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program
    summary.py                prints the tables from those

A line of times.tsv, again.tsv, wrong.tsv, short.tsv, near.tsv, forms.tsv, large.tsv and counted.tsv has a request, its number of lines, what was asked, what was said (an index into said.tsv), and for each command that said so its microseconds in the order of the runs. The other records of a run are lines of needs.tsv as they are."""
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ["times", "again", "wrong", "short", "near", "forms", "large", "counted"]
WAYS: Final = ["today", "selected", "picked"]
Key = tuple[str, str, str]
Said = tuple[str, str]
Record = dict[str, tuple[Said, list[int]]]


def pack(out: Path) -> None:
    said: dict[Said, int] = {}
    other: list[str] = []
    for name in [*RUNS, "needs", "first"]:
        found: dict[tuple[Key, Said], dict[str, list[str]]] = {}
        for line in (out / f"{name}.txt").read_text(encoding="utf-8").splitlines():
            request, lines, what, way, _, *rest = line.split("\t")
            if len(rest) == 3 and rest[2].isdigit() and not what.startswith("look"):
                us, word, whole = rest
                found.setdefault(((request, lines, what), (word, whole)), {}).setdefault(way, []).append(us)
            else:
                other.append("\t".join([name, request, lines, what, way, *rest]))
        rows = ["\t".join([*key, str(said.setdefault(word, len(said))), *(f"{w}={','.join(us)}" for w, us in ways.items())]) for (key, word), ways in found.items()]
        if name in RUNS:
            (HERE / f"{name}.tsv").write_text("".join(r + "\n" for r in rows), encoding="utf-8")
    (HERE / "said.tsv").write_text("".join(f"{i}\t{word}\t{whole}\n" for (word, whole), i in said.items()), encoding="utf-8")
    (HERE / "needs.tsv").write_text("".join(line + "\n" for line in other), encoding="utf-8")


def read(name: str) -> dict[Key, Record]:
    said: dict[str, Said] = {}
    for line in (HERE / "said.tsv").read_text(encoding="utf-8").splitlines():
        i, word, whole = line.split("\t")
        said[i] = (word, whole)
    out: dict[Key, Record] = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, lines, what, i, *ways = line.split("\t")
        for w in ways:
            way, us = w.split("=")
            before = out.setdefault((request, lines, what), {}).get(way)
            if before is not None:
                raise ValueError(f"{request}, {what}, {way}: two answers: {before[0]} and {said[i]}")
            out[request, lines, what][way] = (said[i], [int(x) for x in us.split(",")])
    return out


def table(heads: list[str], rows: list[list[str]]) -> None:
    print("| " + " | ".join(heads) + " |")
    print("| --- |" + " ---: |" * (len(heads) - 1))
    for r in rows:
        print("| " + " | ".join(r) + " |")
    print()


def mid(r: Record, way: str) -> float:
    return statistics.median(r[way][1]) / 1000


def pairs(r: Record, way: str) -> list[float]:
    """The ratio to today's command, run by run."""
    return [a / b for a, b in zip(r[way][1], r["today"][1], strict=True)]


def differences(name: str, records: dict[Key, Record]) -> None:
    """Where the commands don't say the same. A message about a limit names the place where Lean noticed it, so there the first lines are compared too."""
    whole = [(k, r) for k, r in records.items() if len({said for said, _ in r.values()}) > 1]
    first = [(k, r) for k, r in whole if len({word for (word, _), _ in r.values()}) > 1]
    print(f"{name}: {len(records)} questions; in {len(whole)} the commands differ somewhere in the text or the theorem, in {len(first)} in the first line")
    for k, r in first:
        print(f"- {k[0]}, {k[2]}: " + "; ".join(f"{way}: {word[:90]}" for way, ((word, _), _) in r.items()))
    for k, r in records.items():
        if k[2].startswith("right") or name == "forms":
            for way, ((word, _), _) in r.items():
                if "is refused" in word:
                    print(f"- RIGHT EVIDENCE REFUSED: {k}, {way}: {word}")
    print()


def times(title: str, records: dict[Key, Record], *asked: str) -> None:
    print(f"## {title}\n\nMedians in ms, the ratio of the medians to `today`, and the smallest and largest ratio in one round\n")
    rows = []
    for (name, lines, what), r in records.items():
        if what in asked:
            t = mid(r, "today")
            rows.append([name if len(asked) == 1 else f"{name}, {what}", lines, *(f"{mid(r, w):,.0f}" for w in WAYS), *(f"{mid(r, w) / t:.2f}" for w in WAYS[1:]), *(f"{min(pairs(r, w)):.2f} to {max(pairs(r, w)):.2f}" for w in WAYS[1:])])
    table(["Request", "Lines", *WAYS, "selected", "picked", "selected, rounds", "picked, rounds"], rows)
    for (name, _, what), r in records.items():
        for w in WAYS[1:]:
            if (more := mid(r, w) - mid(r, "today")) > 100:
                print(f"100 ms slower: {name}, {what} ({len(r[w][1])} runs), {w}: +{more:,.0f} on {mid(r, 'today'):,.0f}")
    print()


def short(records: dict[Key, Record]) -> None:
    print("## Short evidence\n\nThe sum of the medians, ms, and ratios to it\n")
    for what in ["right", "line 0 wrong", "last line wrong"]:
        found = [r for (_, _, asked), r in records.items() if asked == what]
        sums = {w: sum(mid(r, w) for r in found) for w in WAYS}
        worst = {w: max(mid(r, w) - mid(r, "today") for r in found) for w in WAYS[1:]}
        print(f"{what}, {len(found)} derivations: {sums['today']:,.0f} ms; " + "; ".join(f"{w} {sums[w] / sums['today']:.3f}, largest loss {worst[w]:.0f} ms" for w in WAYS[1:]))
    print()


def needs() -> None:
    lines = [line.split("\t") for line in (HERE / "needs.tsv").read_text(encoding="utf-8").splitlines()]
    looks: dict[str, list[list[str]]] = defaultdict(list)
    limits: dict[tuple[str, str], dict[tuple[str, str], list[str]]] = {}
    for run, request, n, what, way, *rest in lines:
        if what.startswith("look") and run in ("times", "short") and way == "counted":
            looks[run].append([request, n, *rest])
        elif what in ("heartbeats", "depth", "spent"):
            limits.setdefault((request, n), {})[what, way] = rest
        elif what.startswith("look") and run == "forms" and way == "counted":
            looks[run].append([request, what, *rest])
    print("## The look alone\n")
    table(["Request", "Lines", "µs", "objects", "numbers", "zeros", "packs"], [[r[0], r[1], r[2], r[3], r[5], r[6], r[4]] for r in looks["times"]])
    for run in ["short"]:
        us, objects = [int(r[2]) for r in looks[run]], [int(r[3]) for r in looks[run]]
        print(f"{len(us)} short ones: {sum(us) / 1000:.1f} ms together, at most {max(us)} µs and {max(objects)} objects; {sum(r[4] == 'true' for r in looks[run])} pack\n")
    print("Evidence written in other ways\n")
    table(["Request", "Form", "numbers", "zeros", "packs"], [[r[0], r[1].removeprefix("look, "), r[5], r[6], r[4]] for r in looks["forms"]])
    print("## What a command needs\n\nThe smallest `maxHeartbeats` (in Lean's unit) and `maxRecDepth` with which it accepts\n")
    beats = ["today", "selected", "picked", "uncounted"]
    whole = {k: v for k, v in limits.items() if all(("heartbeats", w) in v for w in beats)}
    long_ = [(k, v) for k, v in whole.items() if not k[0].startswith("s")]
    table(["Request", "Lines", *beats, "depth, today", "picked"], [[*k, *(v["heartbeats", w][0] for w in beats), v["depth", "today"][0], v["depth", "picked"][0]] for k, v in long_])
    for w in beats[1:]:
        more = {k[0]: int(v["heartbeats", w][0]) - int(v["heartbeats", "today"][0]) for k, v in whole.items()}
        deeper = [k[0] for k, v in whole.items() if ("depth", w) in v and int(v["depth", w][0]) > int(v["depth", "today"][0])]
        print(f"{w}: needs more heartbeats than today in {sum(m > 0 for m in more.values())} of {len(more)}, at most {max(more.values())} more; less in {sum(m < 0 for m in more.values())}; more depth in {len(deeper)}")
    print("\nHeartbeats of the largest requests, in thousands, when the check begins and when it has ended\n")
    table(["Request", "Lines", "begins", "ended, today", "picked"], [
        [*k, f"{int(v['spent', 'today'][0]) // 1000:,}", *(f"{int(v['spent', w][1]) // 1000:,}" for w in ["today", "picked"])] for k, v in limits.items() if ("heartbeats", "today") not in v])


def first() -> None:
    print("## The kernel's check alone, where line 0 is wrong\n\nMedians in ms, smallest and largest in brackets\n")
    found: dict[tuple[str, str], dict[str, list[int]]] = {}
    for line in (HERE / "needs.tsv").read_text(encoding="utf-8").splitlines():
        run, request, n, what, way, *rest = line.split("\t")
        if run == "first":
            found.setdefault((request, n), {}).setdefault(way, []).append(int(rest[0]) // 1000)
    table(["Request", "Lines", "today", "picked"], [[*k, *(f"{statistics.median(v[w]):,.0f} ({min(v[w])} to {max(v[w])})" for w in ["today", "picked"])] for k, v in found.items()])


def large(records: dict[Key, Record]) -> None:
    print("## Where the ordinary limits stop a command\n")
    table(["Request", "Lines", *WAYS], [[k[0], k[1], *(r[w][0][0][:60].replace("|", "/") for w in WAYS)] for k, r in records.items()])


def counted(records: dict[Key, Record]) -> None:
    print("## A public number that the kernel counts\n")
    for line in (HERE / "needs.tsv").read_text(encoding="utf-8").splitlines():
        if line.startswith("counted\t"):
            _, _, _, what, way, p = line.split("\t")
            print(f"- {way}: {what}: {p}")
    print()
    for (_, _, what), r in records.items():
        print(f"- {what}: " + "; ".join(f"{', '.join(w for w in r if r[w][0][0] == word)}: {word[:110]}" for word in dict.fromkeys(said[0] for said, _ in r.values())))
    print()


def main() -> int:
    if len(sys.argv) > 1:
        pack(Path(sys.argv[2]))
    found = {name: read(name) for name in RUNS}
    times("Long evidence, Lean's ordinary limits", found["times"], "right")
    times("Repeated after the counted run", found["again"], "right")
    times("Wrong lines that looked slower in one run, repeated", found["wrong"], "line 0 wrong", "last line wrong")
    first()
    short(found["short"])
    needs()
    large(found["large"])
    counted(found["counted"])
    print("## The same words and theorem\n")
    for name, records in found.items():
        differences(name, records)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
