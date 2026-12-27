"""Step M107A: time and memory where a number is itself a long computation, for the command as it was and two repairs.

    python3 -B scripts/m107/memory.py

Run it after `lake build Trial` in this directory. Each request is a process of its own, which is stopped after LIMIT seconds. A copy that needs more than CAP kilobytes of memory is stopped too.
"""

import os
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
LIMIT: Final = 100
CAP: Final = 10_000_000
COPIES: Final = ["Now", "Numbers", "Narrow"]
STEPS: Final = [2001, 20001, 200001, 2000001]

HEAD: Final = """import Trial.{copy}
import Cleap.Bridge.M98Client
open Cleap.Bridge.NegTable Cleap.Bridge.M98Client
open Cleap.Bridge.M23Round (Derivation)
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
abbrev long (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n
"""


def request(copy: str, where: str, n: int) -> str:
    k, c = (f"(long {n})", "1") if where == "input" else ("1", f"(Int.ofNat (long {n}))")
    ask = f"(boxes.replyAny (Request.any (boxes.input 5 {k})) runBoxes)"
    return HEAD.replace("{copy}", copy) + f"#confirm_{copy.lower()} {ask} by (.guards (by_ {c})) as r\n"


def resident(group: int) -> int:
    """The kilobytes held by the processes of a group."""
    out = subprocess.run(["ps", "-eo", "pgid=,rss="], check=True, capture_output=True, encoding="utf-8").stdout
    return sum(int(rss) for pgid, rss in (line.split() for line in out.splitlines()) if int(pgid) == group)


def measure(source: Path) -> tuple[float, int, str]:
    log = source.with_suffix(".log")
    with log.open("w", encoding="utf-8") as out:
        start = time.monotonic()
        run = subprocess.Popen(["lake", "env", "lean", str(source)], cwd=HERE, stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
        peak, stopped = 0, ""
        while run.poll() is None:
            peak = max(peak, resident(run.pid))
            if time.monotonic() - start > LIMIT:
                stopped = "no answer in time"
            elif peak > CAP:
                stopped = "too much memory"
            if stopped:
                os.killpg(run.pid, signal.SIGKILL)
                run.wait()
                break
            time.sleep(0.05)
        taken = time.monotonic() - start
    said = log.read_text(encoding="utf-8").splitlines()
    return taken, peak, stopped or (said[0].split("error: ")[-1] if said else "nothing")


def main() -> int:
    source = HERE / ".lake/trials/Memory.lean"
    for where in ["input", "evidence"]:
        for n in STEPS:
            for copy in COPIES:
                source.write_text(request(copy, where, n), encoding="utf-8")
                taken, peak, said = measure(source)
                print(f"  {where:8} {n:>9,} {copy:8} {taken:6.1f} s {peak // 1024:>6,} MB  {said[:150]}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
