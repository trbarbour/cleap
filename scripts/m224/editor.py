#!/usr/bin/env python3
"""Step M224: how long an editor waits for a refusal: editor.py STAGES.lean REQUESTS TEXT NAME WAY ROUND

One server for one way. Two files are open, one for each layout, both with right evidence. Each edit puts other evidence into one of them, and the time is that until the server has answered. Prints a record a line, as Stages.lean writes them, and the first line of each answer."""
from __future__ import annotations

import importlib.util
import sys
import tempfile
from pathlib import Path
from typing import Any, Final


def step_m216() -> Any:
    """Step M216's program, which has the same name as this one."""
    spec = importlib.util.spec_from_file_location("m216_editor", Path(__file__).resolve().parent.parent / "m216" / "editor.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


m216: Final = step_m216()
COMMANDS: Final = {"now": "#logic_neg_confirm", "again": "#logic_neg_confirm", "quick": "#m224_confirm"}
m216.COMMANDS.update(COMMANDS)


def main() -> int:
    stages, requests, text, name, way, turn = sys.argv[1:]
    cases: dict[tuple[str, str], str] = {}
    for line in Path(text).read_text(encoding="utf-8").splitlines():
        who, layout, fault, evidence = line.split("\t")
        if who == name:
            cases[layout, fault] = evidence.replace("\\n", "\n")
    assert len(cases) == 8, f"{name}: {len(cases)} cases"
    head = Path(stages).read_text(encoding="utf-8").rstrip("\n")
    with tempfile.TemporaryDirectory() as folder:
        server = m216.m195.Server(Path(requests))
        layouts = sorted({layout for layout, _ in cases}, reverse=True)
        files = {layout: m216.File(server, Path(folder), head, name, way, layout, cases[layout, "right"]) for layout in layouts}
        for f in files.values():
            assert len(f.said()) == 1 and "there is no result" in f.said()[0], f.said()
        order = list(cases)
        at = int(turn) % len(order)
        for layout, fault in order[at:] + order[:at]:
            f = files[layout]
            waited = f.checked(cases[layout, fault])
            print(name, layout, fault, "editor", round(1000 * waited), sep="\t")
            print(name, layout, fault, "editor said", " | ".join(f.said()), sep="\t", flush=True)
        server.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
