"""Step M194A: what the command says, against step M194's record of its private copy.

    (cd scripts/m194 && lake build)
    python3 scripts/m194a/measure.py runs DIR     # step M194's requests; JOBS processes. Goes on where it ended
    python3 scripts/m194a/measure.py pack DIR
    python3 scripts/m194a/measure.py tables DIR   # DIR or data. Ends with an error if a rule of PROTOCOL.md says stop
"""

import importlib.util
import json
import lzma
import os
import sys
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
os.environ["SIDES"] = "now"
NAMES = ("ways", "plain", "asked")


def load(path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location("m194_measure", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["m194_measure"] = module
    spec.loader.exec_module(module)
    return module


M194 = load(HERE.parent / "m194" / "measure.py")


def runs(out: Path) -> None:
    for run in (M194.ways, M194.plain, M194.asked):
        run(out)


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def reserve() -> dict[tuple[str, int], str]:
    """Step M193's replies with its reserve."""
    lines = lzma.decompress((HERE.parent / "m193" / "data" / "runs.jsonl.xz").read_bytes()).decode().splitlines()
    return {(r["key"], r["limit"]): M194.text(r) for r in map(json.loads, lines) if r["side"] == "part"}


def tables(out: Path) -> None:
    kept, bad = reserve(), []
    for name in NAMES:
        old: dict[tuple[str, Any], str] = {(r["key"], r["limit"]): M194.text(r) for r in M194.records(HERE.parent / "m194" / "data", name) if r["side"] == "both"}
        new: dict[tuple[str, Any], str] = {(r["key"], r["limit"]): M194.text(r) for r in M194.records(out, name)}
        assert set(old) == set(new)
        kinds = Counter[str]()
        for k, text in new.items():
            if text == old[k]:
                kinds["as recorded, with a stopped search" if "the first search" in text else "as recorded"] += 1
            elif name == "ways" and text == kept.get(k) and text.startswith("no result"):
                kinds[f"step M193A's answer: {k[0]} at {k[1]:,}"] += 1
            else:
                bad.append((name, k))
        print(f"{name}, {len(new)} requests: " + "; ".join(f"{kind} {n}" for kind, n in sorted(kinds.items())))
    print(f"anything else: {bad or 'none'}")
    if bad:
        sys.exit("STOP")


def main(args: list[str]) -> None:
    match args:
        case ["runs" | "pack" | "tables" as kind, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"runs": runs, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
