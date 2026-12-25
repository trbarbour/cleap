#!/usr/bin/env python3
"""Step M33: every request that the checked-in Lean files make of a generated table, as `Client.lean`.

    client.py [--check]

It reads `q.reply REQUEST` and `q.replyAny REQUEST` in the text of `Cleap/`, in theorems, definitions and commands alike, and writes one line for each,
under the namespace and the `open` lines of its file. Lean elaborates each request again and logs those that aren't closed terms, such as one under
a quantifier. Nothing is chosen here. `--check` compares with the file that is there, which was written before anything was timed."""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SKIP = {"Cleap/Bridge/NegTable.lean", "Cleap/Bridge/NegTableGen.lean"}  # the definitions of the commands, with no request of their own
HEAD = """import Request
{imports}

/-!
# The requests of the checked-in files (step M33)

Written by `client.py` from the text of `Cleap/` at the commit that `PROTOCOL.md` names. **Not edited by hand.** A line has the query, whether a value or
any result is asked for, and the request as it stands in the file. A request that isn't a closed term there is logged and left out.
-/
"""


def argument(text: str, i: int) -> str | None:
    """The term that starts at `i`: a name, or what stands in parentheses."""
    if text[i] != "(":
        found = re.compile(r"[\w.'«»]+").match(text, i)
        return found[0] if found else None
    depth = 0
    for j in range(i, len(text)):
        depth += (text[j] == "(") - (text[j] == ")")
        if depth == 0:
            return " ".join(text[i:j + 1].split())
    return None


def file(path: Path) -> str:
    text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--.*", "", text)
    text = re.sub(r"^(open .* in)\n\s+", r"\1\n", text, flags=re.M)  # where a comment stood between `open … in` and its command
    seen: list[str] = []
    for m in re.finditer(r"(?<![\w.])([A-Za-z_][\w.']*)\.reply(Any)?\s+", text):
        request = argument(text, m.end())
        local = re.findall(r"^open [^\n]* in$", text[text.rfind("\n\n", 0, m.start()):m.start()], re.M)  # `open … in` before this command
        line = " ".join([*local, f"client_{'any' if m[2] else 'value'} {m[1]} {request}"])
        if request and request != "by" and line not in seen:
            seen.append(line)
    if not seen:
        return ""
    space = re.search(r"^namespace (\S+)", text, re.M)
    assert space, path
    opens = [" ".join(o.split()) for o in re.findall(r"^open [^\n]*(?:\n  [^\n]*)*", text, re.M) if not re.search(r"\bin$", o.strip())]
    return "\n".join([f"\nsection\nset_option m33.file \"{path.relative_to(ROOT)}\"", f"namespace {space[1]}", *opens, *seen, f"end {space[1]}", "end"]) + "\n"


def written() -> str:
    parts, imports = [], []
    for path in sorted((ROOT / "Cleap").rglob("*.lean")):
        name = str(path.relative_to(ROOT))
        if name not in SKIP and "M33" not in name and (part := file(path)):
            parts.append(part)
            imports.append("import " + name.removesuffix(".lean").replace("/", "."))
    return HEAD.format(imports="\n".join(imports)) + "".join(parts) + "\nclient_requests all\n"


def main() -> None:
    target, text = HERE / "Client.lean", written()
    if "--check" in sys.argv:
        assert target.read_text() == text, "Client.lean isn't what the files say"
    else:
        target.write_text(text)
    print(len(re.findall(r"^(?:open .* in )?client_(any|value) ", text, re.M)), "requests")


if __name__ == "__main__":
    main()
