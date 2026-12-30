"""Step M193A: the command itself, against step M193's records.

    (cd scripts/m193 && lake build)
    python3 scripts/m193a/measure.py now DIR          # step M193's requests, asked of the command; JOBS processes. Goes on where it ended
    python3 scripts/m193a/measure.py time DIR 0|1     # the first repeat, and the other two in one process, with nothing else running
    python3 scripts/m193a/measure.py pack DIR
    python3 scripts/m193a/measure.py tables DIR       # DIR or data. Ends with an error if a rule of PROTOCOL.md says stop
"""

import importlib.util
import lzma
import statistics
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def load(path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location("m193_measure", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["m193_measure"] = module
    spec.loader.exec_module(module)
    return module


M193 = load(HERE.parent / "m193" / "measure.py")
LIMITS: tuple[int, ...] = M193.LIMITS[1:]
TIMED = 20_000
NAMES = ("now", "time-0", "time-1")


def now(out: Path) -> None:
    by_query: dict[str, list[Any]] = defaultdict(list)
    for r in M193.requests():
        by_query[r.q].append(r)
    groups = list(by_query.values())
    with ThreadPoolExecutor(M193.JOBS) as pool:
        rs = [x for part in pool.map(lambda i: M193.lean(out, f"n{i:03}", groups[i], lambda _: LIMITS, ("command",)), range(len(groups))) for x in part]
    M193.write(out / "now.jsonl", rs)


def timed(out: Path, repeat: int) -> None:
    # The requests whose joint check was stopped before at 20,000. For every other request the command does what it did.
    at = {(r["key"], r["side"]): M193.verdict(r) for r in M193.records(HERE.parent / "m193" / "data", "runs") if r["limit"] == TIMED}
    stopped = {k for k, side in at if at[k, "command"] == "open" != at[k, "part"]}
    some = [r for r in M193.requests() if r.key in stopped]
    sides = ("command", "rest", "rest", "command") if repeat else ("rest", "command")
    M193.lean(out, f"warm{repeat}", some[:1], lambda _: (TIMED,), sides)
    M193.write(out / f"time-{repeat}.jsonl", M193.lean(out, f"t{repeat}", some, lambda _: (TIMED,), sides))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    old = {(r["key"], r["limit"], r["side"]): r for r in M193.records(HERE.parent / "m193" / "data", "runs")}
    new = {(r["key"], r["limit"]): r for r in M193.records(out, "now")}
    keys = [r.key for r in M193.requests()]
    right = {r.key: r.right for r in M193.requests()}
    assert set(new) == {(k, n) for k in keys for n in LIMITS}
    verdict, text = M193.verdict, M193.text
    differs = [t for t, r in new.items() if text(r) != text(old[(*t, "part")])]
    lost = [t for t, r in new.items() if verdict(old[(*t, "command")]) != "open" == verdict(r)]
    # As in step M193: some requests have no known answer in its list ("open"). The kernel checks what is said there.
    wrong = [t for t, r in new.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
    print(f"{len(keys)} requests, {len(LIMITS)} limits, {len(new)} runs\nlost: {lost or 'none'}; wrong: {wrong or 'none'}; not the reply of step M193's copy: {differs or 'none'}\n")
    for n in LIMITS:
        gained = [k for k in keys if verdict(old[k, n, "command"]) == "open" != verdict(new[k, n])]
        same = sum(text(new[k, n]) == text(old[k, n, "command"]) for k in keys)
        print(f"{n:,}: answered before {sum(verdict(old[k, n, 'command']) != 'open' for k in keys)}, now {sum(verdict(new[k, n]) != 'open' for k in keys)}; the same text {same}; gained {', '.join(gained) or 'none'}")
    for n in LIMITS:
        pairs = [(new[k, n]["beats"], old[k, n, "command"]["beats"]) for k in keys if text(new[k, n]) == text(old[k, n, "command"])]
        print(f"{n:,}: heartbeats where the text is the same, million: before {sum(b for _, b in pairs) / 1e6:.0f}, now {sum(a for a, _ in pairs) / 1e6:.0f}; largest difference of one request {max(abs(a - b) / b for a, b in pairs):.2%}")
    if (out / "time-0.jsonl").exists() or (out / "time-0.jsonl.xz").exists():
        times(out)
    if lost or wrong or differs:
        sys.exit("STOP")


def times(out: Path) -> None:
    got: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    for k in range(2):
        for r in M193.records(out, f"time-{k}"):
            got[r["key"], r["limit"], r["side"]].append(r["us"])
    ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
    print("\nTimes, medians of three, quiet")
    for n in (TIMED,):
        ks = [k for k, m, s in ms if m == n and s == "rest"]
        print(f"{n:,}, {len(ks)} requests: before {sum(ms[k, n, 'rest'] for k in ks) / 1000:.1f} s, now {sum(ms[k, n, 'command'] for k in ks) / 1000:.1f} s")
        d = sorted(((ms[k, n, "command"] - ms[k, n, "rest"], k) for k in ks), reverse=True)
        print("  more than 100 ms slower: " + (", ".join(f"{k} {ms[k, n, 'rest']:.0f} -> {ms[k, n, 'command']:.0f}" for x, k in d if x > 100) or "none") + f"; more than 100 ms faster: {sum(x < -100 for x, _ in d)}; the largest loss {d[0][0]:.0f} ms, {d[0][1]}")


def main(args: list[str]) -> None:
    match args:
        case ["now" | "pack" | "tables" as kind, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"now": now, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case ["time", d, ("0" | "1") as repeat]:
            timed(Path(d).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
