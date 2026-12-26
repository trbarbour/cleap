#!/usr/bin/env python3
"""Step M63: the requests for `m63`, in the form of `scripts/m30/cases.py`.

    cases.py DIR            the files of step M51 in DIR/m51, those of step M46 in DIR/m46, and DIR/tens.in
    cases.py DIR open       DIR/open.in, the requests of step M51 whose second part ran in DIR/m51/*.ran, and DIR/lost.in, the four reported points

PROTOCOL.md describes the sets."""
import importlib.util
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
sys.modules["m34cases"] = m34
spec.loader.exec_module(m34)

M51 = ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider", "near", "small2", "coupled2", "wide2", "wider2", "near2", "crowded")
TENS = m34.Shape("B", 6300, 2000, (2, 4), (3, 5), 60, 300)
LOST = ("T:52", "T:231", "T:603", "T:923")


def main() -> None:
    out = Path(sys.argv[1])
    if sys.argv[2:] == ["open"]:
        lines: list[str] = []
        for name in M51:
            asked, ran = (out / "m51" / f"{name}.in").open(), (out / "m51" / f"{name}.ran").open()
            lines.extend(q for q, r in zip(asked, ran, strict=True) if r.split("\t")[7] != "-")
        assert len({tuple(q.split("\t")[:2]) for q in lines}) == len(lines), "a name twice"
        (out / "open.in").write_text("".join(lines))
        lost = [q for q in lines if q.split("\t")[0] in LOST]
        assert len(lost) == len(LOST)
        (out / "lost.in").write_text("".join(lost))
        print(f"open: {len(lines)} requests")
        return
    for step in ("m30", "m34", "m41", "m51"):
        (out / "m51").mkdir(parents=True, exist_ok=True)
        subprocess.run([sys.executable, "-B", str(HERE.parent / step / "cases.py"), str(out / "m51")], check=True, stdout=subprocess.DEVNULL)
    subprocess.run([sys.executable, "-B", str(HERE.parent / "m46" / "cases.py"), str(out / "m46")], check=True, stdout=subprocess.DEVNULL)
    for name in ("m33", "m45", "parts", "thousands", "scaled"):
        (out / f"{name}.in").write_text((out / "m46" / f"{name}.in").read_text())
    (out / "tens.in").write_text("".join(r.line() for r in m34.draw(TENS)))


if __name__ == "__main__":
    main()
