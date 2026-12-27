#!/usr/bin/env python3
"""Step M144: the requests of PROTOCOL.md as Lean files, by the programs of step M135.

    files.py OLD HELD OUT

reads the `.in` files of `scripts/m135/asked.py` in OLD (seed 1351) and HELD (seed 1441), and writes OUT/ask-NN.lean, four requests in each, and OUT/weeks.lean."""
import sys
from itertools import batched
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m135b"), str(HERE.parent / "lu1")]
import queries as m135b  # type: ignore[import-not-found,unused-ignore]  # noqa: E402
import weeks as lu1  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

COMMANDS = {"find": "#logic_neg_find", "m144": "#m144_find"}
HEAD = m135b.HEAD.replace("import Probe", "import M144Runs")


def runs(name: str, asked: str, commands: dict[str, str], limits: dict[int, int], turn: int) -> list[str]:
    """Each command so many times for each limit, in turns."""
    lines = []
    for limit, times in limits.items():
        for i in range(times):
            order = list(commands.items())
            if (turn + i) % 2:
                order.reverse()
            lines += [f'm135_time "{name}|{word}" {limit} {command} {asked}' for word, command in order]
    return lines


def main() -> None:
    old, held, out = map(Path, sys.argv[1:])
    usual = [(line, {200_000: 3, 20_000: 1, 10_000: 1}) for line in m135b.chosen(old)]
    fresh = [("held-" + line, {200_000: 1}) for kind in ("thick", "digits") for line in (held / f"{kind}.in").read_text().splitlines()[:12]]
    for i, some in enumerate(batched(enumerate(usual + fresh), 4)):
        texts: list[str] = []
        for turn, (text, limits) in some:
            name, n, guards = text.split("\t")
            made = list(m135b.query(name, int(n), guards.split(";"), turn))
            # The definition and its table. The rest are step M135's own runs.
            texts += made[:2]
            q = made[0].split()[2]
            asked = f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
            texts += runs(name, asked, COMMANDS, limits, turn)
        (out / f"ask-{i:02}.lean").write_text(HEAD + "\n".join(texts) + "\n")
    lines = ["import M144Runs", "import Cleap.Bridge.LU1Client", "open Cleap.Bridge.LU1Client"]
    for turn, w in enumerate(lu1.weeks()):
        asked = "ask ⟨" + ", ".join(map(str, w.scaled(4).hours)) + "⟩"
        lines += runs(f"week:{w.name}", asked, {"find": "m135_table", "m144": "m144_table"}, {200_000: 1}, turn)
    (out / "weeks.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
