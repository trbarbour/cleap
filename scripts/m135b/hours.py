#!/usr/bin/env python3
"""Step M135, second part: the weeks of step LU1 with four times the hours, by the table alone. Prints a Lean file.

`m135_table` is `NegFind.reply` with a search that may do nothing."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "lu1"))
import weeks as lu1  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

print("import Probe\nimport Cleap.Bridge.LU1Client\nopen Cleap.Bridge.LU1Client\n")
for turn, w in enumerate(lu1.weeks()):
    asked = "ask ⟨" + ", ".join(map(str, w.scaled(4).hours)) + "⟩"
    commands = [f'm135_time "week:{w.name}|{word}" 200000 {command} {asked}' for word, command in (("show", "#logic_neg_show"), ("table", "m135_table"))]
    print("\n".join(commands if turn % 2 else reversed(commands)))
