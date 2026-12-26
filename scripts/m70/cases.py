#!/usr/bin/env python3
"""Step M70: the requests for `m70`, as PROTOCOL.md describes them, in step M46's format.

    cases.py DIR"""
import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def main() -> None:
    m44, m46 = load("m44", "measure"), load("m46", "cases")
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    sets = {name: [m46.line(r.name, None, r.unknowns, r.guards) for r in rs] for name, rs in m44.requests().items()}
    sets |= {"m45": list(m46.old45()), "thousands": list(m46.thousands())}
    for name, lines in sets.items():
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
