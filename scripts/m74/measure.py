#!/usr/bin/env python3
"""Step M74: each request by each way. PROTOCOL.md has the requests and the limits.

    measure.py DIR     writes DIR/raw.tsv

`run.sh` sets LEAN_PATH. One process at a time."""
import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

SIZES = (3, 300, 3000, 30000, 10 ** 30)
WAYS = ("old", "checker", "inputs")


@dataclass(frozen=True)
class Request:
    name: str
    query: str
    public: Callable[[int], tuple[int, ...]]
    private: Callable[[int], tuple[int, ...]]
    value: Callable[[int], int]
    show: bool = False


REQUESTS = (
    Request("accept", "between", lambda n: (n, 2 * n), lambda n: (n,), lambda n: n, True),
    Request("swapped", "between", lambda n: (2 * n, n), lambda n: (n,), lambda n: n),
    Request("unused large", "unused", lambda n: (2, n), lambda n: (3,), lambda n: 3, True),
    Request("last guard", "last", lambda n: (n,), lambda n: (n, n + 2), lambda n: n + 2),
)


def command(r: Request, way: str, n: int) -> str:
    public = f"[{', '.join(map(str, r.public(n)))}]"
    if way == "show":
        return f'm74_show "{r.name}" {r.query} {public} {r.value(n)}\n'
    return f'm74 "{way}" "{r.name}" {r.query} {public} [{", ".join(map(str, r.private(n)))}] {r.value(n)}\n'


def main(out: Path) -> None:
    out.mkdir(exist_ok=True)
    file = out / "One.lean"
    with (out / "raw.tsv").open("w") as f:
        for n in SIZES:
            for i, r in enumerate(REQUESTS):
                ways = WAYS[i % 3:] + WAYS[:i % 3] + (("show",) if r.show else ())
                for way in ways:
                    file.write_text("import Compare\nopen M74\n" + 3 * command(r, way, n))
                    limit = 20 if n > 30000 else 60
                    p = subprocess.run(["sh", "-c", f'ulimit -v 9000000; exec timeout {limit} lean -j1 -Dbackward.match.sparseCases=false "{file}"'], capture_output=True, text=True)
                    rows = [x.split("\t") for x in p.stdout.splitlines() if x.startswith("RUN\t")]
                    for _, _, _, text, times in rows:
                        print(n, r.name, way, text, times, sep="\t", file=f, flush=True)
                    if len(rows) < 3:
                        print(n, r.name, way, "over" if p.returncode == 124 else f"exit {p.returncode}", "", sep="\t", file=f, flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
