#!/usr/bin/env python3
"""Step M216: what an editor shows and how long it waits, by where the evidence breaks its lines.

    editor.py PARTS.lean REQUESTS OUT NAME...

PARTS.lean is the file that run.sh makes, REQUESTS has a request a line, and the same name with `.text` its evidence in each layout. For each NAME six files are open in one server and take turns. OUT gets one JSON object for each request."""
from __future__ import annotations

import importlib.util
import json
import random
import re
import statistics
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any, Final


def step_m195() -> Any:
    """Step M195's program, which has the same name as this one."""
    spec = importlib.util.spec_from_file_location("m195_editor", Path(__file__).resolve().parent.parent / "m195" / "editor.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


m195: Final = step_m195()

COMMANDS: Final = {"now": "#logic_neg_confirm", "blind": "#blind", "hidden": "#hidden"}
FILES: Final = (("now", "one"), ("now", "lines"), ("now", "narrow"), ("blind", "one"), ("blind", "lines"), ("hidden", "one"))
EDITS: Final = 6
PLACES: Final = 60
m195.SAMPLE = PLACES


class File:
    """One open file. The layouts only turn blanks into line breaks, so an offset in the evidence is the same place in each."""

    def __init__(self, server: Any, folder: Path, head: str, name: str, way: str, layout: str, evidence: str) -> None:
        self.server, self.way, self.key, self.evidence = server, way, f"{way}, {layout}", evidence
        self.head, self.version, self.blanks = f'{head}\n#asked "{name}"\n{COMMANDS[way]} asked.ans by ', 1, 1
        path = folder / f"{name}-{way}-{layout}.lean"
        path.write_text(self.text(evidence), encoding="utf-8")
        self.uri = path.as_uri()
        self.here = {"textDocument": {"uri": self.uri}}
        self.line, self.column = self.head.count("\n"), len(self.head) - self.head.rindex("\n") - 1
        self.starts = [0] + [m.end() for m in re.finditer("\n", evidence)]
        server.tell("textDocument/didOpen", {"textDocument": {"uri": self.uri, "languageId": "lean4", "version": 1, "text": self.text(evidence)}})
        self.wait()

    def text(self, evidence: str) -> str:
        return f"{self.head}{evidence}{' ' * self.blanks}as t\n"

    def wait(self) -> None:
        self.server.ask("textDocument/waitForDiagnostics", {"uri": self.uri, "version": self.version})

    def edit(self, evidence: str) -> None:
        self.version += 1
        self.blanks = 3 - self.blanks
        self.server.tell("textDocument/didChange", {"textDocument": {"uri": self.uri, "version": self.version}, "contentChanges": [{"text": self.text(evidence)}]})

    def checked(self, evidence: str) -> float:
        began = time.monotonic()
        self.edit(evidence)
        self.wait()
        return 1000 * (time.monotonic() - began)

    def said(self) -> list[str]:
        """The first line of each message, of the command alone. The controls leave out the `#`."""
        return [re.sub(rf"^#?{COMMANDS[self.way][1:]}", "#", d["message"].split("\n")[0]) for d in self.server.diagnostics[self.uri] if d["range"]["start"]["line"] >= self.line]

    def position(self, at: int) -> dict[str, int]:
        row = max(i for i, s in enumerate(self.starts) if s <= at)
        return {"line": self.line + row, "character": at - self.starts[row] + (self.column if row == 0 else 0)}

    def offset(self, p: dict[str, int]) -> int:
        row = p["line"] - self.line
        return self.starts[row] + p["character"] - (self.column if row == 0 else 0)

    def hover(self, at: int) -> tuple[list[Any] | None, float]:
        began = time.monotonic()
        found = self.server.ask("textDocument/hover", {**self.here, "position": self.position(at)})
        waited = 1000 * (time.monotonic() - began)
        return ([found["contents"]["value"], self.offset(found["range"]["start"]), self.offset(found["range"]["end"])] if found else None), waited

    def definition(self, at: int) -> list[Any]:
        found = self.server.ask("textDocument/definition", {**self.here, "position": self.position(at)})
        return sorted([Path(g["targetUri"]).name, g["targetSelectionRange"]["start"]["line"]] for g in found or [])

    def uses(self, word: str) -> list[int]:
        where = {**self.here, "position": self.position(self.evidence.index(word) + 1), "context": {"includeDeclaration": False}}
        found = self.server.ask("textDocument/references", where)
        return sorted(self.offset(u["range"]["start"]) for u in found or [] if u["uri"] == self.uri and u["range"]["start"]["line"] >= self.line)


def wrong(evidence: str) -> str:
    """Another last digit in the constant of the middle line."""
    ends = [m.start() for m in re.finditer(r"\d\)⟩", evidence)]
    at = ends[len(ends) // 2]
    return f"{evidence[:at]}{int(evidence[at]) % 9 + 1}{evidence[at + 1:]}"


def some_places(evidence: str, rng: random.Random) -> list[int]:
    """PLACES of those in the first and last line of evidence, with every kind of word there, and PLACES between them."""
    found = m195.places(evidence, rng)
    first, last = evidence.index("⟩"), [m.start() for m in re.finditer("⟩", evidence)][-3]
    near = [w for w in found if w[0] < first or w[0] > last]
    between = [w for w in found if first < w[0] <= last]
    kinds = list({word: (at, word) for at, word in near}.values())
    chosen = {*kinds, *rng.sample(near, min(PLACES, len(near))), *between}
    return sorted(at + (word[0] == ".") for at, word in chosen)


def look(head: str, requests: Path, folder: Path, name: str, texts: dict[str, str]) -> dict[str, Any]:
    server = m195.Server(requests)
    files = [File(server, folder, head, name, way, layout, texts[layout]) for way, layout in FILES]
    asked = some_places(texts["one"], random.Random(f"m216 {name}"))
    report: dict[str, Any] = {"characters": len(texts["one"]), "text lines": {k: t.count("\n") + 1 for k, t in texts.items()}, "places": len(asked)}
    shown, waits, defined, uses, memory = {}, {}, {}, {}, {}
    for f in files:
        print(f"{time.strftime('%X')} {name}, {f.key}", file=sys.stderr, flush=True)
        hovers = [f.hover(at) for at in asked]
        shown[f.key], waits[f.key] = [h for h, _ in hovers], [w for _, w in hovers]
        defined[f.key] = [f.definition(at) for at in asked]
        uses[f.key] = [f.uses(word) for word in m195.CONSTRUCTORS if word in f.evidence]
        memory[f.key] = m195.memory(f.uri)
    first = files[0].key
    same: Callable[[dict[str, list[Any]]], dict[str, int]] = lambda what: {f.key: sum(a == b for a, b in zip(what[first], what[f.key], strict=True)) for f in files}  # noqa: E731
    report |= {"the same hover and range": same(shown), "the same definition": same(defined), "the same uses": same(uses)}
    report |= {"places with a hover": {k: sum(h is not None for h in v) for k, v in shown.items()}, "uses": {k: [len(u) for u in v] for k, v in uses.items()}}
    report |= {"hover ms, median": {k: round(statistics.median(v), 1) for k, v in waits.items()}, "memory MB": memory}
    checks: dict[str, list[int]] = {f.key: [] for f in files}
    firsts: dict[str, list[int]] = {f.key: [] for f in files}
    for turn in range(EDITS):
        for f in files[turn:] + files[:turn]:
            checks[f.key].append(round(f.checked(f.evidence)))
            firsts[f.key].append(round(f.hover(asked[turn])[1]))
    report |= {"check ms after an edit": checks, "first hover ms after an edit": firsts}
    answers: dict[str, list[list[str]]] = {f.key: [f.said()] for f in files}
    for f in files:
        f.checked(wrong(f.evidence))
        answers[f.key].append(f.said())
        f.checked(f.evidence)
        answers[f.key].append(f.said())
        # Two edits 300 ms apart. The answer has to be the one to the last, in both orders.
        for a, b in ((wrong(f.evidence), f.evidence), (f.evidence, wrong(f.evidence))):
            f.edit(a)
            time.sleep(0.3)
            f.checked(b)
            answers[f.key].append(f.said())
    report["right, wrong, right, wrong then right, right then wrong"] = answers
    server.close()
    return report


def main() -> int:
    parts, requests, out, *names = sys.argv[1:]
    texts: dict[str, dict[str, str]] = {}
    for line in Path(requests).with_suffix(".text").read_text(encoding="utf-8").splitlines():
        name, layout, evidence = line.split("\t")
        texts.setdefault(name, {})[layout] = evidence.replace("\\n", "\n")
    results = {}
    for name in names:
        assert all(t.replace("\n", " ") == texts[name]["one"] for t in texts[name].values())
        results[name] = look(Path(parts).read_text(encoding="utf-8").rstrip("\n"), Path(requests), Path(out).parent, name, texts[name])
        print(name, json.dumps(results[name], ensure_ascii=False)[:1500], flush=True)
    Path(out).write_text(json.dumps(results, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
