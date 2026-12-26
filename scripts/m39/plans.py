#!/usr/bin/env python3
"""Step M39: the plans as Lean commands. PROTOCOL.md has the requests and the limits.

    plans.py DIR cold     the sample of step M33 three times and the draw once, a new process for each request and plan; DIR/cold.tsv
    plans.py DIR warm     all client requests by each plan in one process, three times; DIR/warm.tsv
    plans.py DIR show     `#logic_neg_show` itself on all client requests, a process for each of three times; DIR/show.tsv
    plans.py DIR worst    the requests of the challenge on which M30 took longest, and the family `big`, by `today` and `first`; DIR/worst.tsv

`run.sh` sets LEAN_PATH. One process at a time."""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m33"))
import cold as m33  # noqa: E402

m33.LIMIT = 120.0
SLOW = 20.0
PLANS = ("none", "today", "first")
OPTIONS = ["-j1", "-Dbackward.match.sparseCases=false", "-DmaxHeartbeats=0"]


def lean(out: Path, text: str) -> m33.Run:
    work = out / "one"
    work.mkdir(exist_ok=True)
    (work / "One.lean").write_text(text)
    r = m33.run(["lean", *OPTIONS, str(work / "One.lean")], work)
    assert r.code in (0, None) or "maximum recursion depth" in r.out, r.out
    return r


def one(out: Path, source: str, key: str, plan: str) -> tuple[m33.Run, str]:
    client = source == "client"
    file = source if client else str(out / f"{source}.in")
    r = lean(out, "import Plans\n" + "import Client\n" * client + f'm39_one "{file}" "{key}" "{plan}"\n')
    # `today` reads a reply with the recursion depth of `#logic_neg_show`, which isn't enough for every request
    return r, r.out.strip().split("\t", 2)[2] if r.code == 0 else "\t".join(["over" if r.code is None else "deep", "-"] + ["0"] * 7)


def cold(out: Path) -> None:
    sample = [tuple(x.split("\t")[:2]) for x in (HERE.parent / "m33" / "cold-table.tsv").open()]
    sample = list(dict.fromkeys(sample))
    draw = [tuple(x.rstrip("\n").split("\t")) for x in (HERE / "draw.tsv").open()]
    slow = set()
    with (out / "cold.tsv").open("w") as f:
        for repeat in range(3):
            for i, (group, (source, key)) in enumerate([("sample", r) for r in sample] + ([("draw", r) for r in draw] if repeat == 0 else [])):
                if (source, key) in slow:
                    continue
                k = (repeat + i) % 3
                for plan in PLANS[k:] + PLANS[:k]:
                    r, said = one(out, source, key, plan)
                    if r.seconds > SLOW:
                        slow.add((source, key))
                    print(group, source, key, repeat, plan, said, f"{r.seconds:.3f}", r.kilobytes, sep="\t", file=f, flush=True)


def warm(out: Path) -> None:
    m33.LIMIT = 3600.0
    with (out / "warm.tsv").open("w") as f:
        for repeat in range(3):
            r = lean(out, f"import Plans\nimport Client\nm39_client {repeat}\n")
            assert r.code == 0
            f.write(r.out)
            f.flush()


def shown() -> list[str]:
    """The sections of Client.lean, with `#logic_neg_show` for each request, timed. A request that Client.lean leaves out fails, and has no line."""
    lines = subprocess.run([str(HERE.parent / "m33/.lake/build/bin/m33"), "lines"], capture_output=True, text=True, check=True).stdout.splitlines()
    keys: dict[int, str] = {}
    for x in lines:
        n, key = x.split("\t")
        if key not in keys.values():
            keys[int(n)] = key
    sections: list[list[str]] = []
    for i, x in enumerate((HERE.parent / "m33" / "Client.lean").read_text().split("\n"), 1):
        if x == "section":
            sections.append([])
        if not sections or x.startswith("client_requests"):
            continue
        m = re.fullmatch(r"(open .* in )?client_(any|value) (\S+) (.*)", x)
        if m is None:
            sections[-1].append(x)
        elif i in keys:
            reply = "replyAny" if m[2] == "any" else "reply"
            sections[-1].append(f'{m[1] or ""}m39_time "{keys[i]}" #logic_neg_show {m[3]}.{reply} {m[4]} ⟨0, Cleap.Bridge.defaultSchedule, 2⟩')
    return ["\n".join(s) for s in sections]


def show(out: Path) -> None:
    m33.LIMIT = 3600.0
    sections = shown()
    with (out / "show.tsv").open("w") as f:
        for repeat in range(3):
            r = lean(out, "import Plans\nimport Client\n" + "\n".join(sections if repeat % 2 == 0 else sections[::-1]) + "\n")
            assert r.code == 0
            for x in r.out.splitlines():
                if x.startswith("TIME\t"):
                    print(repeat, *x.split("\t")[1:], sep="\t", file=f)


def worst(out: Path) -> None:
    with (out / "worst.tsv").open("w") as f:
        for name in ("many-near", "planted-near", "large-near", "loop-near", "big"):
            path = out / (f"{name}.in" if name == "big" else f"{name}.challenge")
            rows = [x.split("\t") for x in path.open()]
            slowest = [r[0] + "() any" for r in rows] if name == "big" else [r[0] for r in sorted(rows, key=lambda r: -int(r[4]))[:3]]
            for key in slowest:
                for plan in ("today", "first"):
                    r, said = one(out, name, key, plan)
                    print(name, key, plan, said, f"{r.seconds:.3f}", r.kilobytes, sep="\t", file=f, flush=True)


if __name__ == "__main__":
    {"cold": cold, "warm": warm, "show": show, "worst": worst}[sys.argv[2]](Path(sys.argv[1]).resolve())
