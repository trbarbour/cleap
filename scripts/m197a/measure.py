"""Step M197A: the command itself, against step M197's records.

    (cd scripts/m197 && lake build)
    python3 scripts/m197a/measure.py now DIR          # step M197's requests, asked of the command; JOBS processes. Goes on where it ended
    python3 scripts/m197a/measure.py time DIR         # with nothing else running
    python3 scripts/m197a/measure.py pack DIR
    python3 scripts/m197a/measure.py tables DIR       # DIR or data. Ends with an error if a rule of PROTOCOL.md says stop
"""

import importlib.util
import lzma
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def load(path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location("m197_measure", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["m197_measure"] = module
    spec.loader.exec_module(module)
    return module


M197 = load(HERE.parent / "m197" / "measure.py")
LIMITS: tuple[int, ...] = M197.LIMITS
TIMED = 20_000
NAMES = ("now", "time")
Key = tuple[str, int]


def recorded(side: str) -> dict[Key, Any]:
    return {(r["key"], r["limit"]): r for name in M197.RUNS for r in M197.records(HERE.parent / "m197" / "data", name) if r["side"] == side}


def expected(r: Any) -> str:
    """The copy's text. If a found result's check was stopped by the fast way's heartbeats, the check is named."""
    text: str = M197.text(r)
    stopped = any(p["ended"].endswith("while the search ran") for p in M197.of(r, "found"))
    return text.replace("while the search ran", "while what the search found was checked") if stopped else text


def now(out: Path) -> None:
    M197.every(out, "now", M197.Q.requests(), LIMITS, ("command",))


def timed(out: Path) -> None:
    before, copy = recorded("command"), recorded("share")
    some = [r for r in M197.Q.requests() if M197.text(before[r.key, TIMED]) != M197.text(copy[r.key, TIMED])]
    M197.lean(out, "warm", some[:1], (TIMED,), ("left", "command"))
    M197.write(out / "time.jsonl", M197.lean(out, "timed", some, (TIMED,), ("left", "command", "command", "left", "left", "command")))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    before, copy = recorded("command"), recorded("share")
    new = {(r["key"], r["limit"]): r for r in M197.records(out, "now")}
    right = {r.key: r.right for r in M197.Q.requests()}
    keys = list(right)
    assert set(new) == set(before) == set(copy) == {(k, n) for k in keys for n in LIMITS}
    verdict, text = M197.verdict, M197.text
    lost = [t for t in new if verdict(before[t]) != "open" == verdict(new[t])]
    wrong = [t for t, r in new.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
    other = [t for t in new if verdict(new[t]) != verdict(copy[t])]
    renamed = sum(expected(r) != text(r) for r in copy.values())
    words = [t for t in new if t not in other and text(new[t]) != expected(copy[t])]
    print(f"{len(keys)} requests, {len(LIMITS)} limits, {len(new)} runs\nlost: {lost or 'none'}; wrong: {wrong or 'none'}; another verdict than step M197's copy: {other or 'none'}")
    print(f"the check is named in place of the search in {renamed} replies; any other text than the copy's: {words or 'none'}\n")
    for n in LIMITS:
        gained = [k for k in keys if verdict(before[k, n]) == "open" != verdict(new[k, n])]
        same = [k for k in keys if text(new[k, n]) == text(before[k, n])]
        print(f"{n:,}: answered before {sum(verdict(before[k, n]) != 'open' for k in keys)}, now {sum(verdict(new[k, n]) != 'open' for k in keys)}; the same text {len(same)}; gained {len(gained)}: {', '.join(gained) or 'none'}")
        a, b = (sum(r[k, n]["beats"] for k in same) / 1e6 for r in (before, new))
        print(f"    heartbeats where the text is the same, million: before {a:.0f}, now {b:.0f}; largest difference of one request {max(abs(new[k, n]['beats'] / before[k, n]['beats'] - 1) for k in same):.2%}")
    if any(out.glob("time.*")):
        times(out)
    if lost or wrong or other:
        sys.exit("STOP")


def times(out: Path) -> None:
    got: dict[tuple[str, str], list[int]] = defaultdict(list)
    for r in M197.records(out, "time"):
        got[r["key"], r["side"]].append(r["us"])
    assert set(Counter(map(len, got.values()))) == {3}
    ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
    ks = sorted({k for k, _ in ms})
    print(f"\nTimes at {TIMED:,}, medians of three, quiet, {len(ks)} requests: before {sum(ms[k, 'left'] for k in ks) / 1000:.1f} s, now {sum(ms[k, 'command'] for k in ks) / 1000:.1f} s")
    d = sorted(((ms[k, "command"] - ms[k, "left"], k) for k in ks), reverse=True)
    print("  more than 100 ms slower: " + (", ".join(f"{k} {ms[k, 'left']:.0f} -> {ms[k, 'command']:.0f}" for x, k in d if x > 100) or "none") + f"; more than 100 ms faster: {sum(x < -100 for x, _ in d)}")


def main(args: list[str]) -> None:
    match args:
        case ["now" | "time" | "pack" | "tables" as kind, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"now": now, "time": timed, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
