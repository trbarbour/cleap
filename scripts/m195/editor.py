#!/usr/bin/env python3
"""Step M195: what an editor gets at long evidence, and how long it waits. It talks to Lean's server as an editor does.

    editor.py RUNS.lean REQUESTS OUT NAME...

RUNS.lean is the file that run.sh makes, and REQUESTS has a request a line. For each NAME it opens three files with the same evidence: for the command as it was (`before`), for the command now (`now`), and for the command with a reader that tells an editor nothing (`blind`, a control). In each it asks for the hover text and the definition at the same places, and for the uses of each constructor. Then it changes the file and waits until the server has checked it.
OUT gets one JSON object a request, and stdout a line for each. The exit code is 1 if `now` differs from `before` somewhere, or `blind` nowhere."""
from __future__ import annotations

import json
import os
import random
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import IO, Any, Final

PACKAGE: Final = Path(__file__).resolve().parents[1] / "m121"
COMMANDS: Final = {"before": "#m176_before", "now": "#logic_neg_confirm", "blind": "#blind"}
CONSTRUCTORS: Final = (".guards", ".sum", ".div", ".row", ".line")
SAMPLE: Final = 300
EDITS: Final = 6


class Server:
    """Lean's server, asked one thing at a time."""

    def __init__(self, requests: Path) -> None:
        command = ["lake", "env", "lean", "--server", "-Dbackward.match.sparseCases=false", "-DautoImplicit=false"]
        env = {**os.environ, "M195_FILE": str(requests), "M195_MODE": "none"}
        self.process = subprocess.Popen(command, cwd=PACKAGE, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        assert self.process.stdin and self.process.stdout
        self.to: IO[bytes] = self.process.stdin
        self.back: IO[bytes] = self.process.stdout
        self.count = 0
        self.diagnostics: dict[str, list[Any]] = {}
        self.ask("initialize", {"processId": None, "rootUri": PACKAGE.as_uri(), "capabilities": {}})
        self.tell("initialized", {})

    def send(self, message: dict[str, Any]) -> None:
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        self.to.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.to.flush()

    def receive(self) -> dict[str, Any]:
        length = 0
        while (line := self.back.readline().strip()) or not length:
            if line.lower().startswith(b"content-length:"):
                length = int(line.split(b":")[1])
            elif not line and self.process.poll() is not None:
                raise SystemExit("the server has ended")
        message: dict[str, Any] = json.loads(self.back.read(length))
        if message.get("method") == "textDocument/publishDiagnostics":
            self.diagnostics[message["params"]["uri"]] = message["params"]["diagnostics"]
        return message

    def ask(self, method: str, params: dict[str, Any]) -> Any:
        self.count += 1
        self.send({"id": self.count, "method": method, "params": params})
        while True:
            message = self.receive()
            if message.get("id") == self.count and "method" not in message:
                if "error" in message:
                    raise SystemExit(f"{method}: {message['error']}")
                return message["result"]
            if "method" in message and "id" in message:
                self.send({"id": message["id"], "result": None})

    def tell(self, method: str, params: dict[str, Any]) -> None:
        self.send({"method": method, "params": params})

    def close(self) -> None:
        self.ask("shutdown", {})
        self.tell("exit", {})
        self.to.close()
        while self.back.read(4096):
            pass
        self.process.wait(timeout=60)


def places(evidence: str, rng: random.Random) -> list[tuple[int, str]]:
    """Where to ask, with the word there: all of the first line, all of the last, and a sample between them."""
    words = [(m.start(), m.group()) for m in re.finditer(r"\.[a-z]+|\d+|-|⟨|\[|\(", evidence)]
    ends = [m.start() for m in re.finditer(r"⟩", evidence)]
    first, last = ends[0], ends[-3] if len(ends) > 2 else 0
    near = [w for w in words if w[0] < first or w[0] > last]
    between = [w for w in words if first < w[0] <= last]
    return sorted([*near, *rng.sample(between, min(SAMPLE, len(between)))])


def memory(uri: str) -> int:
    """The memory of the server's process for this file without the mapped library, in MB."""
    for p in Path("/proc").glob("[0-9]*"):
        try:
            if uri.encode() in (p / "cmdline").read_bytes():
                return int(next(x for x in (p / "status").read_text().splitlines() if x.startswith("RssAnon")).split()[1]) // 1024
        except (FileNotFoundError, ProcessLookupError, StopIteration):
            continue
    raise SystemExit(f"no process for {uri}")


def look(server: Server, way: str, runs: str, name: str, evidence: str, asked: list[tuple[int, str]], folder: Path) -> dict[str, Any]:
    """Everything about one file."""
    file = folder / f"{name}-{way}.lean"
    head = f'{runs}\n#asked "{name}"\n'
    command = f"{COMMANDS[way]} asked.ans by {evidence}"
    text = f"{head}{command} as t\n"
    file.write_text(text, encoding="utf-8")
    uri, line = file.as_uri(), head.count("\n")
    here = {"textDocument": {"uri": uri}}
    server.tell("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}})
    server.ask("textDocument/waitForDiagnostics", {"uri": uri, "version": 1})
    said = [d["message"].split("\n")[0].replace(COMMANDS[way], "#") for d in server.diagnostics[uri] if d["range"]["start"]["line"] == line]
    start = command.index(evidence)
    hovers, definitions, waits = [], [], []
    for at, _ in asked:
        where = {**here, "position": {"line": line, "character": start + at + (1 if evidence[at] == "." else 0)}}
        began = time.monotonic()
        hover = server.ask("textDocument/hover", where)
        waits.append(1000 * (time.monotonic() - began))
        hovers.append([hover["contents"]["value"], hover["range"]["start"]["character"] - start, hover["range"]["end"]["character"] - start] if hover else None)
        found = server.ask("textDocument/definition", where)
        definitions.append(sorted([Path(g["targetUri"]).name, g["targetSelectionRange"]["start"]["line"]] for g in found or []))
    uses = {}
    for word in CONSTRUCTORS:
        if word in evidence:
            found = server.ask("textDocument/references", {**here, "position": {"line": line, "character": start + evidence.index(word) + 1}, "context": {"includeDeclaration": False}})
            uses[word] = sum(1 for u in found or [] if u["uri"] == uri and u["range"]["start"]["line"] == line and evidence.startswith(word, u["range"]["start"]["character"] - start - (evidence[u["range"]["start"]["character"] - start] != ".")))
    used = memory(uri)
    checked = []
    for version in range(2, EDITS + 2):
        # A blank more or less before the name: the evidence stays right, and the command is elaborated again.
        edited = f"{head}{command}{' ' * (2 - version % 2)}as t\n"
        began = time.monotonic()
        server.tell("textDocument/didChange", {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": edited}]})
        server.ask("textDocument/waitForDiagnostics", {"uri": uri, "version": version})
        checked.append(1000 * (time.monotonic() - began))
    server.tell("textDocument/didClose", here)
    return {"said": said, "hovers": hovers, "definitions": definitions, "uses": uses, "hover ms": waits, "check ms": checked, "memory MB": used}


def number(evidence: str, at: int, word: str, hover: list[Any] | None) -> bool:
    """Whether the hover text at a number says this number and its type. `x` in `-x` has the type of the whole."""
    return hover is not None and re.match(rf"```lean\n-?{word} : (Nat|Int)\n", hover[0]) is not None


def main() -> int:
    runs, requests, out, *names = sys.argv[1:]
    source = Path(runs).read_text(encoding="utf-8")
    evidence_of = {n: e for n, e in (x.split("\t") for x in Path(requests).with_suffix(".text").read_text(encoding="utf-8").splitlines())}
    folder = Path(out).parent
    results, right = {}, True
    for name in names:
        evidence = evidence_of[name]
        asked = places(evidence, random.Random(f"m195 {name}"))
        found = {}
        for way in COMMANDS:
            server = Server(Path(requests))
            found[way] = look(server, way, source, name, evidence, asked, folder)
            server.close()
        before, now, blind = (found[w] for w in COMMANDS)
        numbers = [i for i, (_, word) in enumerate(asked) if word.isdigit()]
        same = {k: sum(a == b for a, b in zip(before[k], now[k], strict=True)) for k in ("hovers", "definitions")}
        report = {
            "lines": evidence.count("⟨") - 1,
            "places": len(asked),
            "the same hover": same["hovers"],
            "the same definition": same["definitions"],
            "a control without information: the same hover": sum(a == b for a, b in zip(before["hovers"], blind["hovers"], strict=True)),
            "numbers asked": len(numbers),
            "that say the number and its type": {w: sum(number(evidence, *asked[i], found[w]["hovers"][i]) for i in numbers) for w in COMMANDS},
            "uses": {word: {"in the text": len(re.findall(re.escape(word) + r"\b", evidence)), **{w: found[w]["uses"][word] for w in COMMANDS}} for word in before["uses"]},
            "said": {w: found[w]["said"] for w in COMMANDS},
            "hover ms, median": {w: round(statistics.median(found[w]["hover ms"]), 1) for w in COMMANDS},
            "hover ms, 95%": {w: round(statistics.quantiles(found[w]["hover ms"], n=20)[-1], 1) for w in COMMANDS},
            "check ms after an edit": {w: [round(x) for x in found[w]["check ms"]] for w in COMMANDS},
            "memory MB": {w: found[w]["memory MB"] for w in COMMANDS},
            "kinds": {word: {w: sorted({str(found[w]["hovers"][i][0]).split("\n")[1] if found[w]["hovers"][i] else "none" for i, (_, x) in enumerate(asked) if x == word}) for w in COMMANDS} for word in CONSTRUCTORS},
        }
        results[name] = report
        right &= same["hovers"] == same["definitions"] == len(asked) and before["uses"] == now["uses"] and before["said"] == now["said"]
        right &= report["a control without information: the same hover"] < len(asked)
        print(name, json.dumps(report, ensure_ascii=False), flush=True)
    Path(out).write_text(json.dumps(results, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0 if right else 1


if __name__ == "__main__":
    sys.exit(main())
