#!/usr/bin/env python3
"""Step M100: the arms as Lean commands. PROTOCOL.md has the requests and the limits.

    compare.py DIR open        the 29 open client requests, three rounds, and the kernel alone once; DIR/open.tsv, DIR/kernel.tsv
    compare.py DIR answers     the other 187 client requests, once; DIR/answers.tsv
    compare.py DIR against     the requests of clients.txt, three rounds; DIR/against.tsv
    compare.py DIR generated   those of keys.tsv, a process for each, three at once: only their heartbeats count; DIR/generated.tsv

`run.sh` sets LEAN_PATH."""
import sys
from concurrent.futures import ThreadPoolExecutor
from importlib import util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)
OPEN = (HERE / "open.txt").read_text().splitlines()


def rows(text: str) -> list[str]:
    return [x for x in text.splitlines() if x.split("\t")[0] in ("PATH", "KERNEL")]


def commands(out: Path, text: list[str], imports: str = "import Costs\nimport Client\n") -> list[str]:
    r = m65.lean(out, imports + "\n".join(text) + "\n", 3600)
    assert r.code == 0, r.out[-3000:]
    return rows(r.out)


def save(path: Path, text: list[str]) -> None:
    with path.open("a") as f:
        print(*text, sep="\n", file=f)


def timed(out: Path, name: str, rounds: int, keys: list[str]) -> None:
    (out / name).unlink(missing_ok=True)
    for i in range(rounds):
        made = m65.sections(f"m100_paths {i}", keys)
        got = commands(out, made if i % 2 == 0 else made[::-1])
        assert len(got) == 5 * len(keys)
        save(out / name, got)


def against(out: Path) -> None:
    asked = [x.split("\t") for x in (HERE / "clients.txt").read_text().splitlines()]
    text = [f'{command} {i} "{key}" ({term})' for i in range(3) for key, term in asked for command in ("m100_paths", "m100_kernel")]
    (out / "against.tsv").write_text("\n".join(commands(out, text, "import Costs\nimport Cleap.Tests.M100Tests\n")) + "\n")


def generated(out: Path) -> None:
    def one(x: str) -> list[str]:
        source, key = x.split("\t")
        work = out / f"work-{key.replace(' ', '-')}"
        work.mkdir(exist_ok=True)
        return commands(work, [f'm100_system 0 "{out / source}.in" "{key}"'], "import Costs\n")

    with ThreadPoolExecutor(3) as pool:
        (out / "generated.tsv").write_text("\n".join(x for xs in pool.map(one, (HERE / "keys.tsv").read_text().splitlines()) for x in xs) + "\n")


if __name__ == "__main__":
    here, what = Path(sys.argv[1]).resolve(), sys.argv[2]
    if what == "open":
        timed(here, "open.tsv", 3, OPEN)
        (here / "kernel.tsv").write_text("\n".join(commands(here, m65.sections("m100_kernel 0", OPEN))) + "\n")
    elif what == "answers":
        lines = m65.subprocess.run([str(m65.M33 / ".lake/build/bin/m33"), "lines"], capture_output=True, text=True, check=True).stdout.splitlines()
        timed(here, "answers.tsv", 1, sorted({x.split("\t")[1] for x in lines} - set(OPEN)))
    else:
        {"against": against, "generated": generated}[what](here)
