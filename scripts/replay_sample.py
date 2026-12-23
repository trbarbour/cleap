#!/usr/bin/env python3
"""Replays declarations of CLeaP that were proved on Lean 4.38 (step I17C, part 2). Not part of the standalone
demonstration in `scripts/constructive-replay`, whose tools it uses.

    replay_sample.py TREE SCOPE TOOLCHAINS OUT

TREE is a copy of CLeaP, built with the source version. SCOPE is a table of `scripts/conservativity`: a name, its
module, its kinds, and the axioms it may use. Each declaration is tried twice: in the kernel of the target version,
and in the source version's own, with the body of `Nat.strongRecOn` replaced. OUT gets the files, and `sample.tsv`
with the verdicts and the seconds, and at its end the peak memory of one program.
"""

from __future__ import annotations

import resource
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "constructive-replay"))

import verify  # noqa: E402


class Sample(verify.Demonstration):
    """The demonstration's tools, on modules that are already built."""

    def __init__(self, tcs: dict[str, verify.Toolchain], work: Path, tree: Path) -> None:
        self.tree = tree / ".lake" / "build" / "lib" / "lean"
        super().__init__(tcs, work)

    def search(self, tc: verify.Toolchain) -> str:
        return f"{self.modules(tc)}:{self.tree}" if tc is self.source else str(self.modules(tc))


def main() -> int:
    if len(sys.argv) != 5:
        print(__doc__, file=sys.stderr)
        return 2
    tree, scope, where, out = (Path(a).resolve() for a in sys.argv[1:])
    out.mkdir(parents=True, exist_ok=True)
    sample = Sample(verify.toolchains(where), out, tree)
    rows = ["declaration\tmodule\tkinds\troute\tverdict\tstock axioms\ttarget axioms\tstatement\treason\tseconds"]
    good = 0
    lines = scope.read_text().splitlines()
    for line in lines:
        name, module, kinds, axioms, *_ = line.split("\t")
        budget = frozenset(axioms.split())
        attempts: tuple[tuple[str, Callable[[], verify.Row]], ...] = (
            ("target kernel", lambda: sample.replay(sample.source, module, name, budget)[0]),
            ("same kernel", lambda: sample.same_kernel(name, budget, module)))
        for route, attempt in attempts:
            start = time.monotonic()
            row = attempt()
            good += row.verdict.startswith("certified")
            rows.append("\t".join((name, module, kinds, route, row.verdict, row.stock_axioms, row.target_axioms,
                                   row.statement, row.reason, f"{time.monotonic() - start:.0f}")))
            print(rows[-1], flush=True)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    summary = f"{good} of {2 * len(lines)} attempts certified; peak memory of one program {peak} MiB"
    (out / "sample.tsv").write_text("\n".join(rows) + f"\n# {summary}\n")
    print(summary)
    return 0 if good == 2 * len(lines) else 1


if __name__ == "__main__":
    sys.exit(main())
