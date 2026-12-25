#!/usr/bin/env python3
"""Step M26: its answers joined with the exclusions of the steps M17, M23 and M24, on the key (system, `any`).

    join.py SCRIPTS [--write]     SCRIPTS is the directory `scripts` of a tree that has the steps M23 and M24

Every claim is checked again here before it counts, on the systems that `check.py` generates: a point against the guards, a sum of step M17 or M24 by its
multipliers, and each line of a derivation of step M23. So a key can't join two different systems. A key that is claimed both ways is an error.
`joined.tsv` has for each request `answer`, `excluded` with the steps that exclude it, or `open`; `--write` writes it."""
import ast
import importlib.util
import re
import sys
from collections import Counter
from pathlib import Path

from check import System, systems, why
from manifest import HERE, Row, frozen, index, numbers

JOINED = HERE / "joined.tsv"


def summed(system: System, multipliers: list[int]) -> bool:
    """The sum of the guards has no negative coefficient and a positive constant, so no natural numbers satisfy it."""
    n, guards = system
    total = [sum(m * cs[j] for m, (cs, _) in zip(multipliers, guards, strict=True)) for j in range(n)]
    return min(total) >= 0 and sum(m * k for m, (_, k) in zip(multipliers, guards, strict=True)) > 0


def derived(system: System, text: str) -> bool:
    """Each line of the derivation follows from the guards, and the last one named can't hold. The form is that of `scripts/m23/Replay.lean`."""
    n, guards = system
    lines: list[Row] = []

    def source(name: str) -> Row:
        i = int(name[1:])
        if name[0] == "u":
            assert i < n
            return [-1 if j == i else 0 for j in range(n)], 0
        return {"r": guards, "l": lines}[name[0]][i]

    *steps, end = text.split(";")
    for step in steps:
        how, says = step.split("=")
        if how.startswith("/"):
            found = re.fullmatch(r"/(\d+)([rlu]\d+)", how)
            assert found, step
            d, (cs, k) = int(found[1]), source(found[2])
            if d == 0 or any(c % d for c in cs):
                return False
            row = [c // d for c in cs], -(-k // d)
        else:
            parts = []
            for part in how.split("+"):
                found = re.fullmatch(r"(\d+)([rlu]\d+)", part)
                assert found, step
                parts.append((int(found[1]), source(found[2])))
            row = [sum(m * cs[j] for m, (cs, _) in parts) for j in range(n)], sum(m * k for m, (_, k) in parts)
        written, constant = says.split(":")
        if row != ([int(c) for c in written.split(",")], int(constant)):
            return False
        lines.append(row)
    assert end[0] == "!", end
    cs, k = source(end[1:])
    return min(cs) >= 0 and k > 0


def exclusions(path: Path, outcome: str | None) -> dict[str, str]:
    """The evidence for each request of E for any value, where the third column is `outcome` or that is None."""
    out: dict[str, str] = {}
    for text in path.open():
        name, value, third, evidence = text.rstrip("\n").split("\t")
        if name.startswith("E:") and value == "any" and outcome in (None, third):
            assert name not in out, f"{name} occurs twice"
            out[name] = evidence
    return out


def early_sums(where: Path, drawn: dict[str, System]) -> dict[str, list[int]]:
    """Step M24's sums at its limit 500, with the scan that it recommends. Its `outcomes.tsv` has only the replies that differ from step M14's, so
    its own independent elimination in `summary.py` is run for all the requests, and must agree with that file on each reply that it lists."""
    spec = importlib.util.spec_from_file_location("m24_summary", where / "summary.py")
    assert spec is not None and spec.loader is not None
    m24 = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = m24
    spec.loader.exec_module(m24)
    listed: dict[str, list[int]] = {}
    for text in (where / "outcomes.tsv").open():
        name, kind, limit, _, _, reply = text.rstrip("\n").split("\t")
        if kind == "open" and limit == "500":
            word, _, vector = reply.split(" ")
            assert word == "sum" and name not in listed, text
            listed[name] = ast.literal_eval(vector)
    out: dict[str, list[int]] = {}
    for name, (n, guards) in drawn.items():
        now = m24.eliminate(guards, list(range(n)), m24.FINDER, 500)
        if now.kind == "sum":
            out[name] = now.vector
        if name not in listed:
            old = m24.eliminate(guards, list(range(n)), m24.OLD, 500)
            assert (old.kind, old.vector) == (now.kind, now.vector), f"{name}: a changed reply that step M24 doesn't list"
    assert all(out.get(name) == vector for name, vector in listed.items()), "step M24's file has other multipliers"
    return out


def refused(system: System, text: str) -> bool:
    """Whether a derivation for another system fails here; it may name a guard that this one doesn't have."""
    try:
        return not derived(system, text)
    except (AssertionError, IndexError):
        return True


def main() -> None:
    scripts, drawn, entries = Path(sys.argv[1]), systems(), frozen()
    m17, m23 = exclusions(HERE / "../m17/outcomes.tsv", "no result"), exclusions(scripts / "m23/derivations.tsv", None)
    m24 = early_sums(scripts / "m24", {e.system: drawn[index(e)] for e in entries})
    print(f"exclusions: step M17 {len(m17)}, step M23 {len(m23)}, step M24 {len(m24)}")
    keys = {e.system for e in entries}
    assert set(m17) <= keys and set(m23) <= keys, "an exclusion of a request that isn't in the manifest"
    counts: Counter[str] = Counter()
    both, out = [], []
    for e in entries:
        system, by = drawn[index(e)], []
        if e.system in m17:
            assert summed(system, numbers(m17[e.system])), f"{e.system}: step M17's sum fails"
            by.append("M17")
        if e.system in m23:
            assert derived(system, m23[e.system]), f"{e.system}: step M23's derivation fails"
            by.append("M23")
        if e.system in m24:
            assert summed(system, m24[e.system]), f"{e.system}: step M24's sum fails"
            by.append("M24")
        answered = e.numbers is not None and e.output is not None and why(system, e.numbers, e.output) is None
        assert answered == (e.numbers is not None), f"{e.system}: the point fails"
        if answered and by:
            both.append(e.system)
        status = "answer" if answered else "excluded" if by else "open"
        counts[f"{status} {'+'.join(by)}".strip()] += 1
        out.append(f"{e.system}\tany\t{status}\t{'+'.join(by) or '-'}\n")
    print(f"{len(entries)} requests: {dict(sorted(counts.items()))}")
    print("claimed both ways:", both or "none")
    print("open:", " ".join(line.split("\t")[0] for line in out if "\topen\t" in line))
    assert not both, "a request has an answer and an exclusion"
    points = [e for e in entries if e.numbers is not None]
    foreign = [refused(drawn[index(e)], text) for e, text in zip(points, m23.values())]
    assert all(foreign), "a derivation for another system was accepted at a request with an answer"
    print(f"control: {len(foreign)} derivations of step M23, each put at a request with an answer, are refused")
    if "--write" in sys.argv:
        JOINED.write_text("".join(out))
        print("written: joined.tsv")
    else:
        assert JOINED.read_text() == "".join(out), "the join differs from joined.tsv"
        print("the same as joined.tsv")


if __name__ == "__main__":
    main()
