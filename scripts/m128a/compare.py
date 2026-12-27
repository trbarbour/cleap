"""Step M128A: compares the lines of Runs.lean from the command before and after. PROTOCOL.md says what is claimed.

    python3 -B scripts/m128a/compare.py DIR

DIR has before-1, after-1, after-2 and before-2. Exits with 1 if a claim fails.
"""

import statistics
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Final

REFUSED: Final = "#logic_neg_confirm: this evidence is refused: "
UNREAD: Final = "#logic_neg_confirm: this evidence is refused, but the reason can't be read:"
STOPPED: Final = "#logic_neg_confirm: The check stopped at "
MORE_US: Final = 100_000
"""Tim hears of a request that takes this many microseconds longer."""


@dataclass(frozen=True)
class Answer:
    valid: bool
    said: str
    constants: str

    def kind(self) -> str:
        if self.constants and not self.said:
            return "accepted"
        for start, kind in [(REFUSED, "refused, with a reason"), (UNREAD, "refused, reason not read"), (STOPPED, "undecided")]:
            if self.said.startswith(start):
                return kind
        return "bare error"


@dataclass(frozen=True)
class Side:
    answers: dict[str, Answer]
    times: dict[str, list[int]]


def read(paths: list[Path]) -> Side:
    answers: dict[str, Answer] = {}
    times: dict[str, list[int]] = {}
    for path in paths:
        for line in path.read_text(encoding="utf-8").splitlines():
            tag, truth, us, said, constants = line.split("\t")
            answer = Answer(truth == "right", said, constants)
            if answers.setdefault(tag, answer) != answer:
                raise SystemExit(f"{tag}: the answers of two turns differ")
            times.setdefault(tag, []).extend(int(t) for t in us.split(","))
    return Side(answers, times)


def failures(before: Side, after: Side) -> list[str]:
    out: list[str] = []
    if before.answers.keys() != after.answers.keys():
        out.append("the requests differ")
    for tag, new in after.answers.items():
        old = before.answers[tag]
        kinds = (old.kind(), new.kind())
        if old.constants != new.constants:
            out.append(f"{tag}: the constants differ")
        if old.said != new.said and kinds[0] != "bare error":
            out.append(f"{tag}: the words of an answer that had a reason differ")
        if new.valid and new.kind().startswith("refused") or not new.valid and new.constants:
            out.append(f"{tag}: a wrong claim")
        if new.kind() == "bare error":
            out.append(f"{tag}: neither refused nor undecided: {new.said}")
    return out


def main() -> int:
    where = Path(sys.argv[1])
    before, after = (read([where / f"{side}-{i}" for i in (1, 2)]) for side in ("before", "after"))
    changes = Counter((a.valid, before.answers[tag].kind(), a.kind()) for tag, a in after.answers.items())
    for (valid, old, new), n in sorted(changes.items()):
        print(f"{n:3} {'right' if valid else 'wrong'} evidence: {old} -> {new}")
    print("request, ms before, ms after, ratio, spread of the runs before (highest / lowest)")
    ratios: dict[str, list[float]] = {}
    for tag, new_times in after.times.items():
        b, a = statistics.median(before.times[tag]), statistics.median(new_times)
        ratios.setdefault(after.answers[tag].kind(), []).append(a / b)
        mark = " gain" if a <= 0.95 * b else " LOSS" if a >= 1.05 * b else ""
        print(f"{tag}\t{b / 1000:.1f}\t{a / 1000:.1f}\t{a / b:.3f}\t{max(before.times[tag]) / min(before.times[tag]):.2f}{mark}")
    for kind, rs in sorted(ratios.items()):
        print(f"{kind}: {len(rs)} requests, ratio at the median {statistics.median(rs):.3f}, from {min(rs):.3f} to {max(rs):.3f}")
    slower = [t for t in after.times if statistics.median(after.times[t]) - statistics.median(before.times[t]) > MORE_US]
    wrong = failures(before, after) + [f"{t}: more than 100 ms longer" for t in slower]
    print("\n".join(wrong) if wrong else "every claim holds")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
