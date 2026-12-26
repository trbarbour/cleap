#!/usr/bin/env python3
"""Step M81: the arms as Lean commands. PROTOCOL.md has the requests and the limits.

    compare.py DIR client          all client requests by each arm in one process, four times; DIR/client.tsv
    compare.py DIR controls        the same requests with each part of the record changed; DIR/controls.tsv
    compare.py DIR generated       the generated requests of step M65, a new process for each request and arm; DIR/generated.tsv
    compare.py DIR repeats KEY…    these client requests eight more times; DIR/repeats.tsv
    compare.py DIR adopted         the command as step M81A left it, and as it was, on all client requests twice; DIR/adopted.tsv
    compare.py DIR adopted KEY…    the same on these client requests, six times; DIR/adopted-repeats.tsv

`run.sh` sets LEAN_PATH. Only `controls`, and `generated` where nothing is timed, use more than one process at a time."""
import sys
from concurrent.futures import ThreadPoolExecutor
from importlib import util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)
ARMS = ("today", "exact", "core", "shown")


def rows(text: str, *kinds: str) -> list[str]:
    return [x for x in text.splitlines() if x.split("\t")[0] in kinds]


def client(out: Path, name: str = "client.tsv", rounds: int = 4, only: list[str] | None = None) -> None:
    with (out / name).open("w") as f:
        for repeat in range(rounds):
            made = m65.sections(f"m81_client {repeat}", only)
            r = m65.lean(out, "import Compare81\nimport Client\n" + "\n".join(made if repeat % 2 == 0 else made[::-1]) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            got = rows(r.out, "RUN", "WHY")
            assert sum(x.startswith("RUN") for x in got) == len(ARMS) * (len(only) if only else 216)
            print(*got, sep="\n", file=f, flush=True)


def adopted(out: Path, only: list[str] | None = None) -> None:
    with (out / ("adopted.tsv" if only is None else "adopted-repeats.tsv")).open("w") as f:
        for repeat in range(2 if only is None else 6):
            made = m65.sections(f"m81_adopted {repeat}", only)
            r = m65.lean(out, "import Adopted\nimport Client\n" + "\n".join(made if repeat % 2 == 0 else made[::-1]) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            got = rows(r.out, "RUN")
            assert len(got) == 2 * (len(only) if only else 216)
            print(*got, sep="\n", file=f, flush=True)


def controls(out: Path) -> None:
    made = m65.sections("m81_spoil")

    def part(i: int) -> list[str]:
        work = out / f"controls{i}"
        work.mkdir(exist_ok=True)
        r = m65.lean(work, "import Compare81\nimport Client\n" + "\n".join(made[i::4]) + "\n", 3600)
        (work / "out.txt").write_text(r.out)
        assert r.code == 0, f"{work}/out.txt: exit {r.code}"
        return rows(r.out, "SPOIL")

    with ThreadPoolExecutor(4) as pool:
        (out / "controls.tsv").write_text("\n".join(x for xs in pool.map(part, range(4)) for x in xs) + "\n")


def generated(out: Path) -> None:
    """The first 19 of the sample are those that step M33 found too hard for today's command. What counts there is how they end, so three run at once. The other 44 are timed, one at a time."""
    todo = [(source, key, arm) for i, (source, key) in enumerate(m65.sample()) for arm in ARMS[i % 4:] + ARMS[:i % 4]]
    hard = 19 * len(ARMS)

    def one(i: int) -> list[str]:
        source, key, arm = todo[i]
        work = out / f"generated{i if i < hard else 'Alone'}"
        work.mkdir(exist_ok=True)
        r = m65.lean(work, f'import Compare81\nm81_system "{out / source}.in" "{key}" "{arm}"\n', 150)
        return rows(r.out, "RUN", "WHY") or [f"RUN\t0\t{key}\t{arm}\t{'over' if r.code is None else f'exit {r.code}'}\t0\t\t0\t-"]

    with (out / "generated.tsv").open("w") as f:
        with ThreadPoolExecutor(3) as pool:
            for got in pool.map(one, range(hard)):
                print(*got, sep="\n", file=f, flush=True)
        for i in range(hard, len(todo)):
            print(*one(i), sep="\n", file=f, flush=True)


if __name__ == "__main__":
    here, what = Path(sys.argv[1]).resolve(), sys.argv[2]
    if what == "repeats":
        client(here, "repeats.tsv", 8, sys.argv[3:])
    elif what == "adopted":
        adopted(here, sys.argv[3:] or None)
    else:
        {"client": client, "controls": controls, "generated": generated}[what](here)
