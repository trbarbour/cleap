#!/usr/bin/env python3
"""Step I34: the integrator's log as a table of selections and landings, without its texts.

    scripts/i34/extract.py LOG > scripts/i34/cycles.json      in a full clone that has refs/i34/<PR> (see the report, section 8)

LOG: what `scripts/integrate.py --log` wrote. For each `order` line (a choice was made): when; the `landed` line before it, unless the queue
was started again in between; how many changes were open and how many of them ready, by the line itself; and `tested`, how many of the ready
ones conflicted with `main` in Lean files only, so that `generated_conflict` built the inventory of `main` to say whether they block.
That is worked out again here from the commits, as are the suites that each landing and the one before it needed. A change that the integrator had marked as blocked isn't tested, so it isn't counted.
"""
from __future__ import annotations

import json
import subprocess
import sys
from datetime import datetime
from pathlib import Path
from typing import Any, Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import change_routes # noqa: E402
import integrate     # noqa: E402

HERE: Final = Path(__file__).resolve().parent
LAZY_FROM: Final = "2026-12-24T21:20:00Z"        # from then on the queue ran with PR 530's selection (the integrator's README)
ONCE_FROM: Final = "2026-12-25T00:22:40Z"        # and from then on with PR 558's: `main`'s generated files are listed once for each `main`


def when(s: str) -> float:
    return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()


def have(sha: str) -> bool:
    return subprocess.run(["git", "cat-file", "-e", f"{sha}^{{commit}}"], capture_output=True, check=False).returncode == 0


def tests_inventory(head: str, main: str) -> bool:
    conflicted = integrate.text_merge([head, main]).conflicted
    return bool(conflicted) and all(p.endswith(".lean") for p in conflicted)


def suites(merge: str) -> str:
    """What a landing changed: "lean", "agda", "lean+agda", or "" for documents only."""
    s = change_routes.suites(integrate.tree_diff(f"{merge}^1", merge))
    return "+".join(name for name, needed in (("lean", s.lean), ("agda", s.agda)) if needed)


def main() -> int:
    lines = [json.loads(x) for x in Path(sys.argv[1]).read_text().splitlines()]
    changes = {x["pr"]: x for x in json.loads((HERE / "landings.json").read_text())["changes"]}
    tip = next(e["main"] for e in lines if e["event"] == "selected")
    after: dict[str, Any] | None = None
    out: list[dict[str, Any]] = []
    for i, e in enumerate(lines):
        if e["event"] == "landed":
            after, tip = e, e["merge"]
        if e["event"] != "order":
            continue
        tested = unknown = 0
        for pr, ready, blocked in e["ready"]:
            if ready is None or (blocked is not None and "conflict with main" not in blocked):
                continue
            heads = [x["head"] for x in changes[pr]["events"] if x["event"] == "Ready" and when(x["recorded"]) <= when(e["at"]) + 2]
            if not heads or not have(heads[-1]):
                unknown += 1
            else:
                tested += tests_inventory(heads[-1], tip)
        chosen = next((x for x in lines[i:] if x["event"] == "selected"), None)
        landed = next((x for x in lines[i:] if x["event"] in ("landed", "order") and x is not e), None)
        out.append({"at": e["at"], "after": None if after is None else after["at"], "open": len(e["ready"]),
                    "ready": sum(r is not None for _, r, _ in e["ready"]), "tested": tested, "unknown": unknown, "lazy": e["at"] >= LAZY_FROM, "once": e["at"] >= ONCE_FROM,
                    "selected": chosen and chosen["at"], "pr": chosen and chosen["pr"], "landed": landed["at"] if landed is not None and landed["event"] == "landed" else None})
        after = None
    # The kind of each landing, and of the last landing before it on main by whatever hand: what decides which store its checks start from.
    merges = {x["pr"]: x["merge"] for x in changes.values() if x.get("merge")}
    for row in out:
        merge = merges.get(row["pr"]) if row["landed"] else None
        row["kind"] = None if merge is None else suites(merge)
        row["before"] = None if merge is None else suites(integrate.git("rev-parse", f"{merge}^1"))
    json.dump(out, sys.stdout, indent=0)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
