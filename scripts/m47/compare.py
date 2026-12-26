#!/usr/bin/env python3
"""Step M47: the arms as Lean commands. PROTOCOL.md has the requests and the limits.

    compare.py DIR client      all client requests by each arm in one process, three times; DIR/client.tsv
    compare.py DIR controls    the same requests with each part of the proposal made wrong; DIR/controls.tsv
    compare.py DIR steps       the run without the kernel, for both kinds of requests, once; DIR/steps.tsv
    compare.py DIR generated   the generated part of step M33's sample, a new process for each request and arm; DIR/generated.tsv

`run.sh` sets LEAN_PATH. `client` and `generated` use one process at a time."""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
M33 = HERE.parent / "m33"
sys.path.insert(0, str(M33))
import cold as m33  # noqa: E402

OPTIONS = ["-j1", "-Dbackward.match.sparseCases=false", "-DmaxHeartbeats=0"]
ARMS = ("none", "today", "equation")


def lean(out: Path, text: str, limit: float) -> m33.Run:
    m33.LIMIT = limit
    work = out / "one"
    work.mkdir(exist_ok=True)
    (work / "One.lean").write_text(text)
    return m33.run(["lean", *OPTIONS, str(work / "One.lean")], work)


def sections(command: str) -> list[str]:
    """The sections of step M33's Client.lean, with this command for each request that it keeps."""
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
        elif i in keys:
            reply = "replyAny" if m[2] == "any" else "reply"
            made[-1].append(f'{m[1] or ""}{command} "{keys[i]}" {m[3]}.{reply} {m[4]} ⟨0, Cleap.Bridge.defaultSchedule, 2⟩')
    return ["\n".join(s) for s in made]


def client(out: Path) -> None:
    with (out / "client.tsv").open("w") as f:
        for repeat in range(3):
            made = sections(f"m47_client {repeat}")
            r = lean(out, "import Compare\nimport Client\n" + "\n".join(made if repeat % 2 == 0 else made[::-1]) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
            assert len(rows) == 3 * 216
            print(*rows, sep="\n", file=f, flush=True)


def steps(out: Path) -> None:
    r = lean(out, "import Compare\nimport Client\n" + "\n".join(sections("m47_steps")) + "\n", 600)
    assert r.code == 0, r.out[-3000:]
    rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("STEPS\t")]
    assert len(rows) == 216
    for source, key in sample():
        r = lean(out, f'import Compare\nm47_system "{out / source}.in" "{key}" "propose"\n', 120)
        [row] = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
        rows.append(f"{source}\t{row}")
    assert all(x.split("\t")[3] == "shown" for x in rows)
    (out / "steps.tsv").write_text("\n".join(rows) + "\n")


def sample() -> list[tuple[str, str]]:
    """The generated part of step M33's sample: the file, and the key."""
    lines = [x.split("\t") for x in (M33 / "cold-table.tsv").read_text().splitlines()]
    return list(dict.fromkeys((x[0], x[1]) for x in lines if x[0] != "client"))


def controls(out: Path) -> None:
    """No times here, so four processes share the sections."""
    made = sections("m47_spoil")

    def part(i: int) -> list[str]:
        work = out / f"controls{i}"
        work.mkdir(exist_ok=True)
        r = lean(work, "import Compare\nimport Client\n" + "\n".join(made[i::4]) + "\n", 3600)
        (work / "out.txt").write_text(r.out)
        assert r.code == 0, f"{work}/out.txt: exit {r.code}"
        return [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("SPOIL\t")]

    with ThreadPoolExecutor(4) as pool:
        rows = [row for part_rows in pool.map(part, range(4)) for row in part_rows]
    assert len(rows) == 2 * 7 * 216
    (out / "controls.tsv").write_text("\n".join(rows) + "\n")


def generated(out: Path) -> None:
    with (out / "generated.tsv").open("w") as f:
        for i, (source, key) in enumerate(sample()):
            for arm in ARMS[i % 3:] + ARMS[:i % 3]:
                r = lean(out, f'import Compare\nm47_system "{out / source}.in" "{key}" "{arm}"\n', 120)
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
    {"client": client, "controls": controls, "steps": steps, "generated": generated}[sys.argv[2]](Path(sys.argv[1]).resolve())
