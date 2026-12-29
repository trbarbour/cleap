#!/usr/bin/env python3
"""Step M173: the requests for `m173`, as PROTOCOL.md describes them: every moment of step M169's streams of the kind `edit`, and of a set that no trial has seen.

    cases.py DIR    writes DIR/requests/SET, a line for each moment, and DIR/truth.tsv.xz with a letter for each: `s` a solution, `f` one in fractions and none in whole numbers, `n` neither.
Needs `pip install z3-solver`. A solution is checked. That there is none is what Z3 says, outside the kernel."""
import importlib.util
import lzma
import multiprocessing
import random
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
M169 = HERE.parent / "m169"
OLD = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held", "drawn", "coarse", "unseen")
NEW = "strange"
SIZE = 500
Row = tuple[tuple[int, ...], int]


def load(path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"{path.parent.name}_{path.stem}", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


def strange(m142: Any) -> list[str]:
    """3 to 7 unknowns, 6 to 12 rows of one to four unknowns, coefficients up to 7, and the edits of the kind `edit`."""
    pick = random.Random(173)
    rs: list[tuple[str, int, list[Row]]] = []
    for i in range(SIZE):
        n = pick.randint(3, 7)
        rows: list[Row] = []
        for _ in range(pick.randint(6, 12)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(1, min(4, n))):
                cs[a] = pick.choice((-7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7))
            rows.append(m142.able((tuple(cs), pick.randint(-15, 15))))
        rs.append((f"{NEW}-{i}", n, rows))
    m125 = m142.M125
    rs = [r for r in rs if not any(map(m125.never, r[2]))]
    out: list[str] = []
    for i, r in enumerate(rs):
        other = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
        out.append(m125.stream(r, other, [k for _ in range(2) for k in pick.sample(m125.CLASSES, len(m125.CLASSES))], pick))
    return out


truth: Any = load(M169 / "truth.py")
why: Any = load(M169 / "why.py")


def show(rows: list[Row]) -> str:
    return ";".join(",".join(map(str, cs)) + f":{k}" for cs, k in rows)


def moments(text: str) -> tuple[list[str], str]:
    """The requests of a stream, and the letter of each."""
    name, n, start, *edits = text.rstrip("\n").split("\t")
    states: list[list[Row]] = [list(map(truth.row, start.split(";")))]
    for edit in edits:
        states.append(truth.after(states[-1], edit))
    said = truth.stream(text.rstrip("\n")).split("\t")[1]
    letters = "".join("s" if a == "s" else "f" if why.fractions(int(n), rows) else "n" for rows, a in zip(states, said, strict=True))
    return [f"{name}/{i}\t{n}\t{show(rows)}\n" for i, rows in enumerate(states)], letters


def main() -> None:
    out = Path(sys.argv[1])
    (out / "requests").mkdir(parents=True)
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run([sys.executable, "-B", str(M169 / "cases.py"), folder], check=True, stdout=subprocess.DEVNULL)
        m160 = load(HERE.parent / "m160" / "cases.py")
        texts = {name: (Path(folder) / f"{name}.edit").read_text().splitlines(keepends=True) for name in OLD}
    texts[NEW] = strange(m160.load(HERE.parent / "m142" / "cases.py"))
    recorded = {(name, stream): said for name, kind, stream, said in (line.rstrip("\n").split("\t") for line in lzma.open(M169 / "recorded" / "truth.tsv.xz", "rt")) if kind == "edit"}
    with multiprocessing.Pool() as pool, lzma.open(out / "truth.tsv.xz", "wt") as said:
        for name, streams in texts.items():
            with (out / "requests" / name).open("w") as f:
                for text, (requests, letters) in zip(streams, pool.imap(moments, streams, 20), strict=True):
                    stream = text.split("\t", 1)[0]
                    assert name == NEW or recorded[name, stream] == "".join("s" if c == "s" else "u" for c in letters), "as step M169 recorded"
                    f.writelines(requests)
                    said.write(f"{name}\t{stream}\t{letters}\n")


if __name__ == "__main__":
    main()
