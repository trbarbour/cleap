#!/usr/bin/env python3
"""Step M72: the arms as Lean commands. PROTOCOL.md has the requests and the limits.

    compare.py DIR client      all client requests by each arm, three times; DIR/client.tsv
    compare.py DIR generated   the generated requests of step M65 by today's command and by the worker, a new parent for each; DIR/generated.tsv
    compare.py DIR large       large inputs of sum2 by today's command and by the worker; DIR/large.tsv
    compare.py DIR controls    every fault, on a request with a result and on one without; DIR/controls.tsv
    compare.py DIR limits      the client and the generated requests once more under Lean's default heartbeat limit, three at a time; DIR/limits.tsv. For what is shown, not for times
    compare.py DIR empty       a worker that imports the same files and does nothing else, ten times; DIR/empty.tsv

`run.sh` sets LEAN_PATH."""
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
M65 = HERE.parent / "m65"
sys.path[:0] = [str(M65), str(HERE.parent / "m33")]
import importlib.util  # noqa: E402

spec = importlib.util.spec_from_file_location("m65compare", M65 / "compare.py")
assert spec and spec.loader
m65 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m65)

SIZES = (1000, 3000, 10000, 30000, 100000, 1000000, 10000000)


def runs(text: str) -> list[str]:
    return [x for x in text.splitlines() if x.startswith(("RUN\t", "WHY\t"))]


def client(out: Path) -> None:
    with (out / "client.tsv").open("w") as f:
        for repeat in range(3):
            made = m65.sections(f"m72_client {repeat}")
            r = m65.lean(out, "import Compare72\nimport Client\n" + "\n".join(made if repeat % 2 == 0 else made[::-1]) + "\n", 5000)
            assert r.code == 0, r.out[-3000:]
            rows = runs(r.out)
            assert sum(x.startswith("RUN") for x in rows) == 3 * 216
            print(*rows, sep="\n", file=f, flush=True)


def generated(out: Path) -> None:
    with (out / "generated.tsv").open("w") as f:
        for i, (source, key) in enumerate(m65.sample()):
            for arm in ("today", "worker") if i % 2 == 0 else ("worker", "today"):
                r = m65.lean(out, f'import Compare72\nm72_system "{out / source}.in" "{key}" "{arm}"\n', 150)
                print(*(runs(r.out) or [f"RUN\t0\t{key}\t{arm}\t{'over' if r.code is None else f'exit {r.code}'}\t0\t0\t0"]), sep="\n", file=f, flush=True)


def limits(out: Path) -> None:
    """`m65.lean` lifts the heartbeat limit unless it is told otherwise. Here nothing is lifted: the kernel gets 200,000, as in a user's file."""
    sample = m65.sample()
    texts = [("client", "import Compare72\nimport Client\n" + "\n".join(m65.sections("m72_client 0")) + "\n")]
    texts += [(f"{key}\t{arm}", f'import Compare72\nm72_system "{out / source}.in" "{key}" "{arm}"\n') for source, key in sample for arm in ("today", "worker")]

    def one(i: int) -> list[str]:
        name, text = texts[i]
        work = out / f"limits{i}"
        work.mkdir(exist_ok=True)
        r = m65.lean(work, text, 3000, ())  # one limit for all, since it is a global of step M33's module
        rows = runs(r.out)
        assert name != "client" or sum(x.startswith("RUN") for x in rows) == 3 * 216, r.out[-3000:]
        return rows or [f"RUN\t0\t{name}\t{'over' if r.code is None else f'exit {r.code}'}\t0\t0\t0"]

    with ThreadPoolExecutor(3) as pool:
        made = list(pool.map(one, range(len(texts))))
    for i, rows in enumerate(made):
        if "\texit " in rows[0]:  # three together can need more memory than there is
            made[i] = one(i)
    (out / "limits.tsv").write_text("\n".join(x for rows in made for x in rows) + "\n")


def large(out: Path) -> None:
    """The parent has a limit of 50 s and 9 GB, as in step M47. The last lines show that it goes on after a worker that ended."""
    head = "import Compare72\nopen Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client\n"
    with (out / "large.tsv").open("w") as f:
        for size in SIZES:
            for arm in ("today", "worker"):
                file = out / "large.lean"
                file.write_text(head + f'm72_one "any {size}" "{arm}" 20000 sum2.replyAny (Request.any (sum2.input {size})) full\n'
                                + 'm72_one "after" "today" 20000 sum2.replyAny (Request.any (sum2.input 2)) full\n')
                start = time.monotonic()
                r = subprocess.run(["sh", "-c", f'ulimit -v 9000000; exec timeout 50 lean -j1 -Dbackward.match.sparseCases=false "{file}"'], capture_output=True, text=True)
                rows = [x[:200] for x in runs(r.stdout)] or ["-"]
                print(size, arm, r.returncode, round((time.monotonic() - start) * 1000), " | ".join(rows).replace("\t", " "), sep="\t", file=f, flush=True)


def controls(out: Path) -> None:
    asks = ("reply (Request.value (sum2.input 2) (.ofNat 4)) full", "reply (Request.value (sum2.input 2) (.ofNat 5)) full")
    text = "import Compare72\nopen Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client\n" + "".join(f'm72_controls "sum2 {i}" sum2.{a}\n' for i, a in zip((4, 5), asks))
    r = m65.lean(out, text, 1800)
    assert r.code == 0, r.out[-3000:]
    (out / "controls.tsv").write_text("\n".join(x for x in r.out.splitlines() if x.startswith(("CONTROL\t", "AFTER\t"))) + "\n")


def empty(out: Path) -> None:
    file = out / "empty.lean"
    file.write_text("import Worker\n")
    with (out / "empty.tsv").open("w") as f:
        for _ in range(10):
            start = time.monotonic()
            subprocess.run(["lean", "-j1", str(file)], check=True)
            print(round((time.monotonic() - start) * 1e6), file=f)


if __name__ == "__main__":
    {"client": client, "generated": generated, "large": large, "empty": empty, "limits": limits, "controls": controls}[sys.argv[2]](Path(sys.argv[1]).resolve())
