"""Step M185: what an editor shows of evidence that `written%` has read. It talks to `lean --server` as an editor does.

    python3 -B scripts/m185/editor.py OUT.json

It opens Editor.lean and asks, for each of its examples: hover and "go to definition" at each kind of token, the coloured tokens, and the places where `Rule.div` is used in the file. OUT.json has the answers, and stdout a table.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import IO, Any

ROOT = Path(__file__).resolve().parents[2]
FILE = Path(__file__).with_name("Editor.lean")
URI = FILE.as_uri()
# What is asked about: a name for it, the words to look for in the line, and how far into them.
TOKENS = {
    ".guards": (".guards", 2),
    "derivation ⟨": ("⟨[", 0),
    "list [": ("[⟨", 0),
    ".div": (".di", 2),
    "divisor 2000": ("2000", 1),
    ".row": (".row", 2),
    "number 1": ("[1,", 1),
    "number -4": ("-4", 1),
    "constant 7": ("7)", 0),
    ".line": (".line", 2),
}


class Server:
    """A language server, asked one thing at a time."""

    def __init__(self) -> None:
        command = ["lake", "env", "lean", "--server", "-Dbackward.match.sparseCases=false", "-DautoImplicit=false"]
        self.process = subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        assert self.process.stdin and self.process.stdout
        self.to: IO[bytes] = self.process.stdin
        self.back: IO[bytes] = self.process.stdout
        self.count = 0
        self.diagnostics: list[Any] = []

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
            self.diagnostics = message["params"]["diagnostics"]
        return message

    def ask(self, method: str, params: dict[str, Any]) -> Any:
        self.count += 1
        self.send({"id": self.count, "method": method, "params": params})
        while True:
            message = self.receive()
            if message.get("id") == self.count and "method" not in message:
                return message.get("result", message.get("error"))

    def tell(self, method: str, params: dict[str, Any]) -> None:
        self.send({"method": method, "params": params})


def tokens(data: list[int], legend: list[str]) -> list[tuple[int, int, str]]:
    """The coloured tokens as (line, column, kind)."""
    found, line, column = [], 0, 0
    for i in range(0, len(data), 5):
        line, column = line + data[i], data[i + 1] + (0 if data[i] else column)
        found.append((line, column, legend[data[i + 3]]))
    return found


def main() -> None:
    text = FILE.read_text()
    lines = text.split("\n")
    server = Server()
    started = server.ask("initialize", {"processId": None, "rootUri": ROOT.as_uri(), "capabilities": {}})
    legend: list[str] = started["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"]
    server.tell("initialized", {})
    server.tell("textDocument/didOpen", {"textDocument": {"uri": URI, "languageId": "lean4", "version": 1, "text": text}})
    server.ask("textDocument/waitForDiagnostics", {"uri": URI, "version": 1})
    coloured = tokens(server.ask("textDocument/semanticTokens/full", {"textDocument": {"uri": URI}})["data"], legend)
    out: dict[str, Any] = {}
    for at, line in enumerate(lines):
        if not line.startswith("example"):
            continue
        name, evidence = line.split("-- ")[1], lines[at + 1]
        shown: dict[str, Any] = {}
        for token, (words, further) in TOKENS.items():
            if words not in evidence:
                continue
            position = {"line": at + 1, "character": evidence.index(words) + further}
            where = {"textDocument": {"uri": URI}, "position": position}
            hover = server.ask("textDocument/hover", where)
            goal = server.ask("textDocument/definition", where)
            shown[token] = {
                "hover": hover["contents"]["value"] if hover else None,
                "hover covers": evidence[hover["range"]["start"]["character"] : hover["range"]["end"]["character"]] if hover else None,
                "definition": sorted({Path(g.get("targetUri", g.get("uri"))).name for g in goal or []}),
            }
        out[name] = {
            "tokens": shown,
            "coloured": [f"{evidence[c:].split(' ')[0]} {kind}" for (l, c, kind) in coloured if l == at + 1],
            "messages": [d["message"].split("\n")[0] for d in server.diagnostics if d["range"]["start"]["line"] == at + 1],
        }
    first = next(i for i, line in enumerate(lines) if "-- lean" in line) + 1
    place = {"textDocument": {"uri": URI}, "position": {"line": first, "character": lines[first].index(".div") + 2}}
    uses = server.ask("textDocument/references", {**place, "context": {"includeDeclaration": False}})
    out["uses of Rule.div in this file"] = [lines[u["range"]["start"]["line"] - 1].split("-- ")[1] for u in uses or [] if u["uri"] == URI]
    server.ask("shutdown", {})
    server.tell("exit", {})
    server.to.close()
    while server.back.read(4096):
        pass
    server.process.wait(timeout=30)
    Path(sys.argv[1]).write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
    for name, found in out.items():
        print(f"\n{name}")
        if isinstance(found, list):
            print("  ", found)
            continue
        for token, answer in found["tokens"].items():
            print(f"  {token:14} {str(answer['hover'])[:70]!r} over {str(answer['hover covers'])[:30]!r}; {answer['definition']}")
        print("  coloured:", found["coloured"], "\n  messages:", found["messages"])


main()
