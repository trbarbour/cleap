"""Step M166A: compares the lines of step M139A's Runs.lean from the command before and after. PROTOCOL.md says what is claimed.

    python3 -B scripts/m166a/answers.py DIR

DIR has before-1, after-1, after-2 and before-2. Exits with 1 if a claim fails.
"""

import re
import statistics
import sys
from collections import Counter
from dataclasses import replace
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m128a"))
from compare import MORE_US, Answer, Side, read  # noqa: E402

THEOREM: Final = ".m139a"
CONSTANT: Final = re.compile(r"([^\s:]+):(\d+):(none|\(some \d+\)):(\[[^\]]*\])")
"""A name, a hash of its type, one of its value or proof, and its axioms."""


def claimed(constants: str) -> str:
    """The theorem with its statement and axioms, and the other constants with their names and axioms."""
    found = CONSTANT.findall(constants)
    if "".join(constants.split()) != "".join("".join(f"{n}:{t}:{p}:{a}".split()) for n, t, p, a in found):
        raise ValueError(f"not a list of constants: {constants}")
    out = [f"{name}:{statement if name.endswith(THEOREM) else ''}:{axioms}" for name, statement, _, axioms in found]
    if out and not any(THEOREM + ":" in c for c in out):
        raise SystemExit(f"constants without the theorem: {constants}")
    return " ".join(out)


def of_claims(side: Side) -> dict[str, Answer]:
    return {tag: replace(a, constants=claimed(a.constants)) for tag, a in side.answers.items()}


def failures(before: dict[str, Answer], after: dict[str, Answer]) -> list[str]:
    out: list[str] = []
    if before.keys() != after.keys():
        raise SystemExit("the requests differ")
    for tag, new in after.items():
        old = before[tag]
        if new != old and old.kind() != "undecided":
            out.append(f"{tag}: another answer: {old} -> {new}")
        if new.valid and new.kind().startswith("refused") or not new.valid and new.constants:
            out.append(f"{tag}: a wrong claim")
        if new.kind() == "bare error":
            out.append(f"{tag}: neither refused nor undecided: {new.said}")
    return out


def main() -> int:
    where = Path(sys.argv[1])
    before, after = (read([where / f"{side}-{i}" for i in (1, 2)]) for side in ("before", "after"))
    old, new = of_claims(before), of_claims(after)
    wrong = failures(old, new)
    for (valid, was, now), n in sorted(Counter((a.valid, old[t].kind(), a.kind()) for t, a in new.items()).items()):
        print(f"{n:3} {'right' if valid else 'wrong'} evidence: {was} -> {now}")
    print("request, ms before, ms after, ratio")
    for tag, times in after.times.items():
        b, a = statistics.median(before.times[tag]), statistics.median(times)
        print(f"{tag}\t{b / 1000:.1f}\t{a / 1000:.1f}\t{a / b:.3f}")
        if a - b > MORE_US:
            wrong.append(f"{tag}: more than 100 ms longer")
    print("\n".join(wrong) if wrong else "every claim holds")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
