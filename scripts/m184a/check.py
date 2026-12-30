#!/usr/bin/env python3
"""Step M184A: replies of `#logic_neg_show (explaining)`, compared with step M184's record and with an older checkout.

    python3 scripts/m184a/check.py DIR [BASE]    # asks the command, four processes at once, and prints the counts

It asks the 2,145 requests of `scripts/m184/runs.jsonl` with the word and without. With the word the reply has to be the one without it, and then the recorded explanation, which step M184 compared with trying every case without Lean. BASE is a
checkout from before this step with a finished build: its replies without the word have to be the same, byte for byte. First `lake build Cleap.Bridge.M177Client Cleap.Bridge.NegFind` and the other clients in the project.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOBS = os.cpu_count() or 1
MARK = "M184A\n"
PART = 50
"""Requests in one file. The slow queries stand together, so short files share them out."""


def load() -> Any:
    """Step M177's program, for its requests."""
    spec = importlib.util.spec_from_file_location("m177_run", HERE.parent / "m177" / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m177_run"] = module
    spec.loader.exec_module(module)
    return module


M177 = load()
HEAD = "".join(f"import Cleap.Bridge.M{n}Client\n" for n in M177.CLIENTS) + "import Cleap.Bridge.NegFind\nopen Cleap.Bridge.NegTable\n"


def replies(root: Path, path: Path, asked: list[str], words: tuple[str, ...]) -> list[list[str]]:
    """For each request the reply to each form of the command, from the messages that Lean prints."""
    path.write_text(HEAD + "".join(f'#print "M184A"\n#logic_neg_show {w}{x}\n' for x in asked for w in words) + '#print "M184A"\n')
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=root, capture_output=True, text=True, check=False)
    if r.returncode:
        sys.exit(r.stdout[-3000:] + r.stderr[-1000:])
    said = r.stdout.split(MARK)[1:-1]
    assert len(said) == len(asked) * len(words) and all(x.strip() for x in said)
    return [said[i : i + len(words)] for i in range(0, len(said), len(words))]


def everywhere(root: Path, out: Path, asked: list[str], words: tuple[str, ...]) -> list[list[str]]:
    with ThreadPoolExecutor(JOBS) as pool:
        return [x for part in pool.map(lambda i: replies(root, out / f"ask{i}.lean", asked[i : i + PART], words), range(0, len(asked), PART)) for x in part]


def main(args: list[str]) -> None:
    if len(args) not in (1, 2):
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asks = M177.asks()
    record = [json.loads(x) for x in (HERE.parent / "m184" / "runs.jsonl").read_text().splitlines()]
    assert [r["index"] for r in record] == list(range(len(asks))) and [r["key"] for r in record] == [a.key for a in asks]
    said = everywhere(ROOT, out, [a.lean() for a in asks], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{r['key']}:\n{more}" for r, (plain, more) in zip(record, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{r['said']}\n"]
    print(f"requests: {len(asks)}, explained: {sum(r['short'] is not None for r in record)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if len(args) == 2:
        before = everywhere(Path(args[1]).resolve(), out, [a.lean() for a in asks], ("",))
        changed = [r["key"] for r, (plain, _), (old,) in zip(record, said, before, strict=True) if plain != old]
        print(f"without the word, other than before: {len(changed)}" + "".join(f"\n  {x}" for x in changed[:10]))
        wrong += changed
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
