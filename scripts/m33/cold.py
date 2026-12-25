#!/usr/bin/env python3
"""Step M33: whole Lean commands, each in a new process, and the memory of the compiled search. PROTOCOL.md has the sample and the limits.

    cold.py DIR sample      the sample, DIR/sample.tsv
    cold.py DIR cold        each request of the sample by each finder and order three times, DIR/cold.tsv
    cold.py DIR table       the same for today's command, DIR/cold-table.tsv; a request that passed the limit once isn't run again
    cold.py DIR show        the command `#logic_neg_show` itself on the client requests of the sample, three times, DIR/show.tsv
    cold.py DIR memory      each set by each way in one process, DIR/memory.tsv

`run.sh` sets LEAN_PATH. One process at a time."""
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import NamedTuple

SETS = ("client", "narrow", "wide", "equalities", "neighbours", "permuted")
WAYS = ("table", "elim", "bound", "elim-bound", "bound-elim")
# today's command has no evidence but its own search
RUNS = [("none", "table")] + [("evidence", w) for w in WAYS[1:]]
TABLE = [("none", "table"), ("evidence", "table")]
REPLAYS = [("replay", "elim"), ("replay", "bound")]
LIMIT = 60.0
HERE = Path(__file__).resolve().parent


class Run(NamedTuple):
    seconds: float
    kilobytes: int
    code: int | None  # None: stopped at the limit
    out: str


def run(command: list[str], cwd: Path) -> Run:
    start = time.monotonic()
    process = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    late = threading.Event()

    def stop() -> None:
        late.set()
        process.kill()

    timer = threading.Timer(LIMIT, stop)
    timer.start()
    assert process.stdout
    out = process.stdout.read()
    _, status, usage = os.wait4(process.pid, 0)
    seconds = time.monotonic() - start
    timer.cancel()
    process.returncode = os.waitstatus_to_exitcode(status)
    return Run(seconds, usage.ru_maxrss, None if late.is_set() else process.returncode, out)


def kind(answer: str, evidence: str) -> str:
    return f"{answer} {evidence}"


def sample(out: Path) -> None:
    with (out / "sample.tsv").open("w") as f:
        for s in SETS:
            taken: dict[tuple[str, str], int] = {}
            for line in (out / f"{s}.replies").open():
                fields = line.rstrip("\n").split("\t")
                pair = kind(*fields[11:13]), kind(*fields[14:16])
                taken[pair] = taken.get(pair, 0) + 1
                if taken[pair] <= 2:
                    print(s, fields[0], *pair, sep="\t", file=f)


def lean(out: Path, source: str, key: str, way: str, mode: str) -> tuple[Run, int]:
    work = out / "one"
    work.mkdir(exist_ok=True)
    file, target = work / "One.lean", work / "One.olean"
    target.unlink(missing_ok=True)
    imports = "import Prove\n" + ("import Client\n" if source == "client" else "")
    name = source if source == "client" else str(out / f"{source}.in")
    file.write_text(f'{imports}m33_one "{name}" "{key}" "{way}" "{mode}"\n')
    r = run(["lean", "-j1", "-Dbackward.match.sparseCases=false", "-DmaxHeartbeats=0", "-o", str(target), str(file)], work)
    assert r.code in (0, None), r.out
    return r, target.stat().st_size if r.code == 0 else 0


def commands(out: Path, name: str, usual: list[tuple[str, str]], once: list[tuple[str, str]]) -> None:
    requests = [line.split("\t")[:2] for line in (out / "sample.tsv").open()]
    over = set()
    with (out / name).open("w") as f:
        for repeat in range(3):
            for source, key in requests:
                if (source, key) in over:
                    continue
                runs = usual + (once if repeat == 0 else [])
                start = repeat * 2 % len(usual)
                turned = runs[start:] + runs[:start]
                for mode, way in turned if repeat % 2 == 0 else turned[::-1]:
                    r, size = lean(out, source, key, way, mode)
                    if r.code is None and way == "table":
                        over.add((source, key))
                    what, search, kernel = r.out.strip().split("\t") if r.code == 0 else ("over", "0", "0")
                    print(source, key, repeat, mode, way, what, search, kernel, f"{r.seconds:.3f}", r.kilobytes, size, sep="\t", file=f, flush=True)


def cold(out: Path) -> None:
    commands(out, "cold.tsv", RUNS, REPLAYS)


def table(out: Path) -> None:
    commands(out, "cold-table.tsv", TABLE, [])


def shown(line: int) -> str:
    """The command on the request at a line of Client.lean, under the namespace and the `open` lines that it has there."""
    text = (HERE / "Client.lean").read_text().split("\n")
    head = max(i for i in range(line) if text[i] == "section")
    before = [x for x in text[head + 2:line - 1] if not re.match(r"(open .* in )?client_", x)]
    m = re.fullmatch(r"(open .* in )?client_(any|value) (\S+) (.*)", text[line - 1])
    assert m, text[line - 1]
    reply = "replyAny" if m[2] == "any" else "reply"
    return "\n".join([*before, f"{m[1] or ''}#logic_neg_show {m[3]}.{reply} {m[4]} ⟨0, Cleap.Bridge.defaultSchedule, 2⟩", f"end {before[0].split()[1]}"])


def show(out: Path) -> None:
    listed = subprocess.run([str(HERE / ".lake/build/bin/m33"), "lines"], capture_output=True, text=True, check=True).stdout.splitlines()
    lines: dict[str, int] = {}
    for x in listed:
        n, key = x.split("\t")
        lines.setdefault(key, int(n))
    keys = [parts[1] for x in (out / "sample.tsv").open() if (parts := x.split("\t"))[0] == "client"]
    work = out / "one"
    with (out / "show.tsv").open("w") as f:
        for repeat in range(3):
            for key in keys:
                for mode in ("none", "show"):
                    (work / "Show.lean").write_text("import Client\n" + (shown(lines[key]) + "\n" if mode == "show" else ""))
                    r = run(["lean", "-j1", "-Dbackward.match.sparseCases=false", "-DmaxHeartbeats=0", str(work / "Show.lean")], work)
                    assert r.code in (0, None), (key, r.out)
                    said = " ".join(r.out.split())[:120] or "-"
                    assert (mode == "show") == (said != "-"), r.out
                    print(key, repeat, mode, f"{r.seconds:.3f}", r.kilobytes, "over" if r.code is None else said, sep="\t", file=f, flush=True)


def memory(out: Path) -> None:
    with (out / "memory.tsv").open("w") as f:
        for s in SETS:
            for way in WAYS:
                r = run([str(HERE / ".lake/build/bin/m33"), "only", way, "client" if s == "client" else str(out / f"{s}.in")], out)
                print(s, way, r.out.strip() if r.code == 0 else "over", f"{r.seconds:.3f}", r.kilobytes, sep="\t", file=f, flush=True)


if __name__ == "__main__":
    {"sample": sample, "cold": cold, "table": table, "show": show, "memory": memory}[sys.argv[2]](Path(sys.argv[1]).resolve())
