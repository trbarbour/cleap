#!/usr/bin/env python3
"""Step M219: generated queries with a `match` on a `Bool` unknown, against a truth that is worked out without moving or splitting anything. PROTOCOL.md has the rules.

measure.py ask SEED COUNT OUT      ask about COUNT queries of this seed, and write OUT/SEED.jsonl
measure.py judge FILE ...          compare the recorded replies with the truth
"""

import itertools
import json
import lzma
import random
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOP = 24  # Numbers of an input that the truth looks at.
INPUTS = ("n", "m")


@dataclass(frozen=True)
class Num:
    value: int


@dataclass(frozen=True)
class Name:
    name: str


@dataclass(frozen=True)
class Add:
    left: "Term"
    right: "Term"


@dataclass(frozen=True)
class Match:
    name: str
    yes: "Term"
    no: "Term"


@dataclass(frozen=True)
class Guard:
    """`left + by ≤ right` between names, or `by ≤ right` where `left` is `None`."""

    left: str | None
    by: int
    right: str
    body: "Term"


@dataclass(frozen=True)
class Free:
    name: str
    kind: str
    body: "Term"


@dataclass(frozen=True)
class Let:
    name: str
    value: "Term"
    body: "Term"


@dataclass(frozen=True)
class Choice:
    left: "Term"
    right: "Term"


Term = Num | Name | Add | Match | Guard | Free | Let | Choice
Env = dict[str, int | bool | None]  # `None` is a name without a value.


def text(t: Term) -> str:
    match t:
        case Num(k):
            return ".succ (" * (k - 1) + ".succ .zero" + ")" * (k - 1) if k else ".zero"
        case Name(x):
            return x
        case Add(l, r):
            return f"Cleap.Std.add ({text(l)}) ({text(r)})"
        case Match(x, yes, no):
            return f"match {x} with | true => ({text(yes)}) | false => ({text(no)})"
        case Guard(l, by, r, body):
            return f"atom!({by if l is None else f'{l} + {by}' if by else l} ≤ {r}) &> ({text(body)})"
        case Free(x, kind, body):
            return f"let {x} : {kind} := free; {text(body)}"
        case Let(x, value, body):
            return f"let {x} : N := ({text(value)}); {text(body)}"
        case Choice(l, r):
            return f"({text(l)}) <|> ({text(r)})"


def results(t: Term, env: Env) -> set[int]:
    """Every result, by a loop over the values of each unknown. Each name has one value, or none: that matters only where the name is used, since the language is lazy."""
    match t:
        case Num(k):
            return {k}
        case Name(x):
            return set() if (v := env[x]) is None else {int(v)}
        case Add(l, r):
            return {a + b for a in results(l, env) for b in results(r, env)}
        case Match(x, yes, no):
            return results(yes if env[x] else no, env)
        case Guard(l, by, r, body):
            small, large = 0 if l is None else env[l], env[r]
            return results(body, env) if small is not None and large is not None and small + by <= large else set()
        case Free(x, kind, body):
            # Every unknown number has a guard that keeps it below an input.
            values: list[int | bool] = [False, True] if kind == "Bool" else list(range(TOP + 1))
            return set().union(*(results(body, {**env, x: v}) for v in values))
        case Let(x, value, body):
            return set().union(*(results(body, {**env, x: v}) for v in (None, *results(value, env))))
        case Choice(l, r):
            return results(l, env) | results(r, env)


@dataclass(frozen=True)
class Query:
    name: str
    body: Term


@dataclass(frozen=True)
class Request:
    query: Query
    inputs: tuple[int, int]
    value: int | None
    changing: str | None

    @property
    def key(self) -> str:
        n, m = self.inputs
        return f"{self.query.name} {n} {m} {'any' if self.value is None else self.value} {self.changing or 'plain'}"

    def holds(self, **other: int) -> bool:
        rs = results(self.query.body, {**dict(zip(INPUTS, self.inputs, strict=True)), **other})
        return bool(rs) if self.value is None else self.value in rs


def query(rng: random.Random, name: str) -> Query:
    """One to three `Bool` unknowns, an unknown number, a name with a value, guards, and a result. Names are used again on purpose."""

    def total(nums: list[str], bools: list[str], depth: int) -> Term:
        kind = rng.choices(["name", "number", "add", "match"], [4, 2, 3 if depth else 0, 5 if depth and bools else 0])[0]
        if kind == "name":
            return Name(rng.choice(nums))
        if kind == "number":
            return Num(rng.randint(0, 3))
        left, right = total(nums, bools, depth - 1), total(nums, bools, depth - 1)
        return Add(left, right) if kind == "add" else Match(rng.choice(bools), left, right)

    def guarded(nums: list[str], body: Term, most: int) -> Term:
        for _ in range(rng.randint(0, most)):
            body = Guard(rng.choice([None, *nums]), rng.randint(1, 4), rng.choice(nums), body)
        return body

    def branch(nums: list[str], bools: list[str]) -> Term:
        return guarded(nums, total(nums, bools, 1), 1)

    def value(nums: list[str], bools: list[str]) -> Term:
        if rng.random() < 0.4:
            return Match(rng.choice(bools), branch(nums, bools), branch(nums, bools))
        # A name with an unknown of its own, and sometimes a `Bool` with a name that is used outside.
        own = rng.choice(["c", "a"])
        inner = ["z", *nums]
        body = guarded(inner, Match(own, total(inner, [own, *bools], 1), total(inner, [own, *bools], 1)), 1)
        return Free(own, "Bool", Free("z", "N", Guard("z", 0, rng.choice(nums), body)))

    bools = ["a", "b"][: rng.randint(1, 2)]
    nums = [*INPUTS, "x"]
    y = value(nums, bools)
    seen = [*nums, "y", "y"]
    shape = rng.choice(["sum", "sum", "match", "choice"])
    end: Term
    if shape == "sum":
        end = total(seen, bools, 2)
    elif shape == "match":
        end = Match(rng.choice(bools), branch(seen, bools), branch(seen, bools))
    else:
        end = Choice(branch(seen, bools), total(seen, bools, 2))
    body: Term = Free("x", "N", Guard("x", 0, rng.choice(INPUTS), Let("y", y, guarded(seen, end, 2))))
    for b in reversed(bools):
        body = Free(b, "Bool", body)
    return Query(name, body)


def has_match(t: Term) -> bool:
    return isinstance(t, Match) or any(has_match(x) for x in vars(t).values() if isinstance(x, Num | Name | Add | Match | Guard | Free | Let | Choice))


def queries(seed: int, count: int) -> list[Query]:
    rng = random.Random(f"m219 {seed}")
    return [q for q in (query(rng, f"q{seed}_{i}") for i in range(count)) if has_match(q.body)]


def requests(seed: int, q: Query) -> Iterator[Request]:
    """For two pairs of inputs: any result, a number that is a result, and one next to it that isn't. Each with a change where there is no such result."""
    rng = random.Random(f"m219 {seed} {q.name}")
    for _ in range(2):
        inputs = (rng.randint(0, 6), rng.randint(0, 6))
        rs = results(q.body, dict(zip(INPUTS, inputs, strict=True)))
        misses = [v for v in range(max(rs, default=6) + 3) if v not in rs]
        values: list[int | None] = [None, *([rng.choice(sorted(rs))] if rs else []), rng.choice(misses)]
        for v in values:
            missing = not rs if v is None else v not in rs
            yield Request(q, inputs, v, rng.choice(INPUTS) if missing else None)


HEAD = """import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M219Reply
set_option linter.unusedVariables false
open Cleap.Std (N)
syntax (name := ask219) "#ask219 " str (ppSpace ident)? " of " ident (ppSpace num)* (" for " num)? : command
open Lean Meta Elab Command Cleap.Bridge.M219Reply in
@[command_elab ask219] def elabAsk : CommandElab := fun stx => do
  withScope (fun s => { s with opts := Cleap.Bridge.NegShow.options s.opts }) do
  liftTermElabM do
    let key : TSyntax `str := ⟨stx[1]⟩
    let q ← elabQuery ⟨stx[4]⟩ (stx[5].getArgs.map (⟨·⟩)) (stx[6].getArgs[1]?.map (⟨·⟩))
    let x := stx[2].getArgs[0]?.map fun x => (x.getId.toString, (q.inputs.findIdx? (·.1 == x.getId)).getD 0)
    -- What was read is what was meant.
    let given := s!"{q.inputs.reverse.map (·.2)} {q.value} {x.map (·.1)}"
    let t0 ← IO.monoMsNow
    let s ← say q x
    let t1 ← IO.monoMsNow
    logInfo (toString (Json.mkObj [("key", key.getString), ("ms", (t1 - t0 : Nat)), ("read", given), ("text", s)]).compress)
"""


def run(name: str, out: Path, groups: list[tuple[Query, list[Request]]]) -> list[dict[str, object]]:
    lines = [HEAD]
    for q, rs in groups:
        lines.append(f"@[logic] def {q.name} (n : N) (m : N) : N := {text(q.body)}")
        for r in rs:
            n, m = r.inputs
            lines.append(f'#ask219 "{r.key}" {r.changing or ""} of {q.name} {n} {m}{"" if r.value is None else f" for {r.value}"}')
    path = out / f"{name}.lean"
    path.write_text("\n".join(lines) + "\n")
    done = subprocess.run(["lake", "env", "lean", "--json", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    found = list[dict[str, object]]()
    for line in done.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] == "information" and message["data"].startswith('{"key"'):
            found.append(json.loads(message["data"]))
        elif message["severity"] == "error":
            found.append({"error": message["data"], "file": name, "line": message["pos"]["line"]})
    return found


def ask(seed: int, count: int, out: Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    todo = [(q, list(requests(seed, q))) for q in queries(seed, count)]
    size = 5
    with ThreadPoolExecutor(3) as pool:
        parts = list(pool.map(lambda i: run(f"part{seed}_{i}", out, todo[i : i + size]), range(0, len(todo), size)))
    first = [r for p in parts for r in p]
    said = {str(r["key"]): str(r["text"]) for r in first if "key" in r}
    # The number that a line names is asked again on the same query.
    again = list[tuple[Query, list[Request]]]()
    for q, rs in todo:
        more = [Request(q, changed(r, n), r.value, None) for r in rs if r.changing for n in named(said.get(r.key, ""), r)]
        if more:
            again.append((q, more))
    with ThreadPoolExecutor(3) as pool:
        later = list(pool.map(lambda i: run(f"again{seed}_{i}", out, again[i : i + size]), range(0, len(again), size)))
    lines = [json.dumps({"seed": seed, "count": count}), *(json.dumps(r, ensure_ascii=False) for r in itertools.chain(first, *later))]
    (out / f"{seed}.jsonl").write_text("\n".join(lines) + "\n")


def changed(r: Request, n: int) -> tuple[int, int]:
    return (n, r.inputs[1]) if r.changing == "n" else (r.inputs[0], n)


def line_of(said: str, r: Request) -> str:
    return next((x for x in said.splitlines() if re.match(rf"{r.changing}(:|, for the result)", x)), "")


def named(said: str, r: Request) -> list[int]:
    return [int(x) for x in re.findall(r"enough \((\d+)\)", line_of(said, r))]


def faults(r: Request, said: str) -> Iterator[str]:
    """What the reply says and the truth denies."""
    true = r.holds()
    if said.startswith("has a result") and not true:
        yield "a result that there isn't"
    if said.startswith(("no result", "this value is excluded")) and true:
        yield "no result, and there is one"
    if m := re.match(r"has a result: (\d+)", said):
        if int(m[1]) not in results(r.query.body, dict(zip(INPUTS, r.inputs, strict=True))):
            yield f"{m[1]} isn't a result"
        if r.value is not None and int(m[1]) != r.value:
            yield "another result than was asked for"
    elif said.startswith("has a result"):
        yield "a result without its number"
    if not r.changing:
        return
    line, today = line_of(said, r), r.inputs[INPUTS.index(r.changing)]
    works = [k for k in range(TOP + 1) if r.holds(**{r.changing: k})]
    up, down = min((k for k in works if k > today), default=None), max((k for k in works if k < today), default=None)
    if "no number helps" in line and works:
        yield f"no number helps, and {works[0]} does"
    for k in named(said, r):
        if k <= TOP and k not in works:
            yield f"{k} isn't enough"
    if "undecided" not in line:
        for sign, near in (("more", up), ("less", down)):
            m = re.search(rf"exactly (\d+) {sign} is enough \((\d+)\)", line)
            if m and int(m[2]) <= TOP and int(m[2]) != near:
                yield f"{m[2]} isn't the nearest, {near} is"
            if not m and near is not None and "is enough" in line:
                yield f"{near} isn't named"


def kind(said: str) -> str:
    return "yes" if said.startswith("has a result") else "no" if said.startswith(("no result", "this value is excluded")) else "open"


def records(path: Path) -> list[dict[str, object]]:
    raw = lzma.decompress(path.read_bytes()).decode() if path.suffix == ".xz" else path.read_text()
    return [json.loads(x) for x in raw.splitlines()]


def parse(key: str, by_name: dict[str, Query]) -> Request:
    name, n, m, v, c = key.split(" ")
    return Request(by_name[name], (int(n), int(m)), None if v == "any" else int(v), None if c == "plain" else c)


def judge(paths: list[Path]) -> None:
    wrong = 0
    for path in paths:
        head, *rows = records(path)
        qs = {q.name: q for q in queries(int(str(head["seed"])), int(str(head["count"])))}
        errors = [r for r in rows if "error" in r]
        rows = [r for r in rows if "key" in r]
        counts, changes, split, ms = Counter[str](), Counter[str](), 0, sorted(int(str(r["ms"])) for r in rows)
        for row in rows:
            r, said = parse(str(row["key"]), qs), str(row["text"])
            split += "\nhere alternative" in said
            counts[f"truth {'yes' if r.holds() else 'no'}, reply {kind(said)}"] += 1
            if r.changing:
                line = line_of(said, r)
                changes["nothing said" if not line or "isn't read" in line else "open" if "undecided" in line else "no number helps" if "no number" in line else "nearest"] += 1
            meant = f"[{r.inputs[0]}, {r.inputs[1]}] {'none' if r.value is None else f'(some {r.value})'} {f'(some {r.changing})' if r.changing else 'none'}"
            assert row["read"] == meant, (row["read"], meant)
            for f in faults(r, said):
                wrong += 1
                print(f"FAULT {r.key}: {f}")
        print(f"seed {head['seed']}: {len(qs)} queries, {len(rows)} requests, {split} read with cases, {len(errors)} errors")
        for name, c in (("replies", counts), ("lines about a change", changes)):
            print(f"  {name}: " + ", ".join(f"{k}: {v}" for k, v in sorted(c.items())))
        print(f"  ms: median {ms[len(ms) // 2]}, ninth tenth {ms[len(ms) * 9 // 10]}, longest {ms[-1]}")
        for e in errors[:5]:
            print(f"  error in {e['file']} line {e['line']}: {str(e['error'])[:300]}")
    print(f"FAULTS: {wrong}")
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["ask", seed, count, out]:
            ask(int(seed), int(count), Path(out).resolve())
        case ["judge", *files] if files:
            judge([Path(f) for f in files])
        case _:
            sys.exit(__doc__)
