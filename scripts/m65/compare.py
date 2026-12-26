#!/usr/bin/env python3
"""Step M65: the arms as Lean commands. PROTOCOL.md has the requests and the limits.

    compare.py DIR client      all client requests by each arm in one process, three times; DIR/client.tsv
    compare.py DIR repeats     eight more runs of the client requests where an arm lost more than 30 ms; DIR/repeats.tsv
    compare.py DIR limits      the same once, with Lean's default heartbeat limit; DIR/limits.tsv
    compare.py DIR controls    the same requests with each part of the record changed; DIR/controls.tsv
    compare.py DIR generated   the generated requests of keys.tsv, a new process for each request and arm; DIR/generated.tsv
    compare.py keys FILE       keys.tsv, from the results of step M47 in FILE

`run.sh` sets LEAN_PATH. Only `controls` uses more than one process at a time."""
import re
import subprocess
import sys
from collections import defaultdict
from collections.abc import Container
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
M33 = HERE.parent / "m33"
sys.path.insert(0, str(M33))
import cold as m33  # noqa: E402

OPTIONS = ["-j1", "-Dbackward.match.sparseCases=false"]
NO_LIMIT = "-DmaxHeartbeats=0"
ARMS = ("today", "exact", "core")


def lean(out: Path, text: str, limit: float, options: tuple[str, ...] = (NO_LIMIT,)) -> m33.Run:
    m33.LIMIT = limit
    work = out / "one"
    work.mkdir(exist_ok=True)
    (work / "One.lean").write_text(text)
    return m33.run(["lean", *OPTIONS, *options, str(work / "One.lean")], work)


def sections(command: str, only: Container[str] | None = None) -> list[str]:
    """The sections of step M33's Client.lean, with this command for each request that it keeps, or for these keys."""
    lines = subprocess.run([str(M33 / ".lake/build/bin/m33"), "lines"], capture_output=True, text=True, check=True).stdout.splitlines()
    keys: dict[int, str] = {}
    for x in lines:
        n, key = x.split("\t")
        if key not in keys.values():
            keys[int(n)] = key
    assert len(keys) == 216
    made: list[list[str]] = []
    for i, x in enumerate((M33 / "Client.lean").read_text().split("\n"), 1):
        if x == "section":
            made.append([])
        if not made or x.startswith("client_requests"):
            continue
        m = re.fullmatch(r"(open .* in )?client_(any|value) (\S+) (.*)", x)
        if m is None:
            made[-1].append(x)
        elif i in keys and (only is None or keys[i] in only):
            reply = "replyAny" if m[2] == "any" else "reply"
            made[-1].append(f'{m[1] or ""}{command} "{keys[i]}" {m[3]}.{reply} {m[4]} ⟨0, Cleap.Bridge.defaultSchedule, 2⟩')
    return ["\n".join(s) for s in made]


def client(out: Path) -> None:
    with (out / "client.tsv").open("w") as f:
        for repeat in range(3):
            made = sections(f"m65_client {repeat}")
            r = lean(out, "import Compare\nimport Client\n" + "\n".join(made if repeat % 2 == 0 else made[::-1]) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
            assert len(rows) == 3 * 216
            print(*rows, sep="\n", file=f, flush=True)


def repeats(out: Path) -> None:
    times: dict[tuple[str, str], list[int]] = defaultdict(list)
    for x in (out / "client.tsv").read_text().splitlines():
        _, key, arm, _, total, *_ = x.split("\t")
        times[key, arm].append(int(total))
    chosen = {k for k, a in times if median(times[k, a]) - median(times[k, "today"]) > 30_000}
    with (out / "repeats.tsv").open("w") as f:
        for repeat in range(8):
            r = lean(out, "import Compare\nimport Client\n" + "\n".join(sections(f"m65_client {repeat}", chosen)) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
            assert len(rows) == 3 * len(chosen)
            print(*rows, sep="\n", file=f, flush=True)


def limits(out: Path) -> None:
    r = lean(out, "import Compare\nimport Client\n" + "\n".join(sections("m65_client 0")) + "\n", 3600, ())
    assert r.code == 0, r.out[-3000:]
    rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
    whys = [x for x in r.out.splitlines() if x.startswith("WHY\t")]
    assert len(rows) == 3 * 216
    (out / "limits.tsv").write_text("\n".join(rows + whys) + "\n")


def sample() -> list[tuple[str, str]]:
    """The generated requests: the file, and the key."""
    return [(x.split("\t")[0], x.split("\t")[1]) for x in (HERE / "keys.tsv").read_text().splitlines()]


def keys(results: Path) -> None:
    """Those that today's command couldn't show in step M47, and every third one of the others."""
    rows = [x.split("\t") for x in results.read_text().splitlines()]
    today = [(x[0], x[1], x[3]) for x in rows if x[2] == "today"]
    hard = [x for x in today if x[2] != "shown"]
    chosen = hard + [x for x in today if x[2] == "shown"][::3]
    (HERE / "keys.tsv").write_text("".join("\t".join(x) + "\n" for x in chosen))


def controls(out: Path) -> None:
    """No times here, so four processes share the sections."""
    made = sections("m65_spoil")

    def part(i: int) -> list[str]:
        work = out / f"controls{i}"
        work.mkdir(exist_ok=True)
        r = lean(work, "import Compare\nimport Client\n" + "\n".join(made[i::4]) + "\n", 3600)
        (work / "out.txt").write_text(r.out)
        assert r.code == 0, f"{work}/out.txt: exit {r.code}"
        return [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("SPOIL\t")]

    with ThreadPoolExecutor(4) as pool:
        rows = [row for part_rows in pool.map(part, range(4)) for row in part_rows]
    assert len({x.split("\t")[0] for x in rows}) == 216
    (out / "controls.tsv").write_text("\n".join(rows) + "\n")


def generated(out: Path) -> None:
    with (out / "generated.tsv").open("w") as f:
        for i, (source, key) in enumerate(sample()):
            for arm in ARMS[i % 3:] + ARMS[:i % 3]:
                r = lean(out, f'import Compare\nm65_system "{out / source}.in" "{key}" "{arm}"\n', 120)
                rows = [x.split("\t") for x in r.out.splitlines() if x.startswith("RUN\t")]
                if rows:
                    [[_, k, _, how, total, steps, text]] = rows
                    assert k == key
                    if how != "shown":
                        how = "depth" if "maximum recursion depth" in r.out else how
                else:
                    how, total, steps, text = "over" if r.code is None else f"exit {r.code}", "0", "", "0"
                print(source, key, arm, how, total, steps, text, f"{r.seconds:.3f}", r.kilobytes, sep="\t", file=f, flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "keys":
        keys(Path(sys.argv[2]))
    else:
        {"client": client, "repeats": repeats, "limits": limits, "controls": controls, "generated": generated}[sys.argv[2]](Path(sys.argv[1]).resolve())
