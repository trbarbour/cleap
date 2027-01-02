#!/usr/bin/env python3
"""A line each minute from the quiet parts of the Agda check: does it change nothing else? (step CAF25; doc/reports/REPORT-CAF25.md)

    trial.py patch          the change of agda/scripts/check.sh, as `git apply` takes it
    trial.py faults         the landed script and the changed one side by side, with a stand-in for Agda: about a minute
    trial.py real DIR       both on the real parts routes, clients and generator; DIR gets what they said. Needs Nix, about ten minutes

Everything happens on copies. Exit codes: 0 as expected, 1 not.
"""
from __future__ import annotations

import argparse
import difflib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
CHECK: Final = "agda/scripts/check.sh"
TRAP: Final = """trap 'rm -rf "$tmp"' EXIT\n"""
ENDS: Final = """trap 'kill "$teller" 2>/dev/null || :; wait "$teller" 2>/dev/null || :; rm -rf "$tmp"' EXIT\n"""
STARTS: Final = """if wants routes || wants clients || wants generator; then exec {alive}> >(tell $$ 60); teller=$!; """ + ENDS.rstrip("\n") + "; fi\n"
BASE: Final = "ee6f58ca95016c5ff6ebb078d4919f7ee78657e3"        # PR 1699
PLACE: Final = "agda --version\n"
LINE: Final = re.compile(r"^progress after \d+ s: .*\n", re.M)


def once(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1, (text.count(old), old)
    return text.replace(old, new)


def changed(script: str) -> str:
    return once(script, PLACE, PLACE + "\n" + (HERE / "tell.sh").read_text(encoding="utf-8") + STARTS + "\n")


def landed() -> str:
    """The script before the change. Since step I51 the tree has the changed one."""
    return subprocess.run(["git", "-C", AGDA.parent, "show", f"{BASE}:{CHECK}"], capture_output=True, text=True, check=True).stdout


def patch() -> int:
    old = landed()
    sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), changed(old).splitlines(True), "a/" + CHECK, "b/" + CHECK))
    return 0


# --- The stand-in ------------------------------------------------------------------------------------------------------------------------------

# In place of Agda, for the part `generator`, which calls it four times: for its version, twice to accept a file and once to refuse one.
AGENT: Final = r"""#!/usr/bin/env bash
case $1 in --version) echo "a stand-in"; exit 0;; esac
mkdir -p _build; f=${1##*/}; : > "_build/$f""i"; : > '@READY@'
@DO@
case $1 in src/Reuse.agda) echo 'it has type Agrees twoOthersᴱ twoOthersᴸ observePair'; exit 42;; *) echo "Checking $1"; exit 0;; esac
"""


@dataclass(frozen=True)
class Ran:
    code: int
    out: str
    err: str            # without the lines of progress
    told: tuple[str, ...]
    left: tuple[str, ...]       # processes of its session that are still there when it has ended
    later: tuple[str, ...]      # and 1.5 s after that, if somebody still holds its output: longer than from one line of progress to the next
    late: float         # seconds from its end until nobody held its output any more


def session(leader: int) -> list[str]:
    """The processes of this session, but for zombies."""
    found = []
    for p in Path("/proc").iterdir():
        if p.name.isdigit():
            try:
                f = (p / "stat").read_text().rsplit(")", 1)[1].split()
                if int(f[3]) == leader and f[0] != "Z":
                    found.append(p.name + " " + (p / "cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace").strip()[:80])
            except (OSError, IndexError):
                continue
    return found


def plain(text: str) -> str:
    """Without what differs between any two runs: names of temporary directories, process numbers, and the script's own line numbers."""
    text = re.sub(r"/tmp/caf25-\w+", "COPY", re.sub(r"/tmp/(?:[\w./-]*?/)?tmp\.\w+", "TMP", text))
    return re.sub(r"(check\.sh: line )\d+:(?: +\d+ )?", r"\1N: ", text)


def run(script: str, do: str = "", part: Sequence[str] = ("generator",), stop: tuple[int, float] | None = None, group: bool = False) -> Ran:
    """The script on a copy of the study, with the stand-in first on the path. `stop`: a signal, and how many seconds after the first call of Agda; to the script alone, or
    to all that it started too."""
    with tempfile.TemporaryDirectory(prefix="caf25-") as d:
        repo, bin_ = Path(d) / "study", Path(d) / "bin"
        subprocess.run(["mkdir", "-p", repo, bin_], check=True)
        packed = subprocess.run(["git", "-C", AGDA.parent, "archive", "HEAD", "agda"], capture_output=True, check=True).stdout
        subprocess.run(["tar", "x", "-C", repo], input=packed, check=True)
        (repo / CHECK).write_text(script, encoding="utf-8")
        (bin_ / "agda").write_text(AGENT.replace("@READY@", str(Path(d) / "ready")).replace("@DO@", do), encoding="utf-8")
        (bin_ / "agda").chmod(0o755)
        env = {"PATH": f"{bin_}:{os.environ['PATH']}", "HOME": d, "CLEAP_AGDA_TOOLCHAIN": "1", "LANG": "C.UTF-8", "out": "exported, as by nix-shell"}
        with (Path(d) / "out").open("w+", encoding="utf-8") as out, (Path(d) / "err").open("w+", encoding="utf-8") as err:
            r, w = os.pipe()        # as another reader of its output: it gets an end only when nobody can write any more
            p = subprocess.Popen([repo / CHECK, *part], env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True, pass_fds=(w,))
            os.close(w)
            if stop is not None:
                while not (Path(d) / "ready").exists():         # the copying before the first call may take any time
                    assert p.poll() is None, "it ended before it called Agda"
                    time.sleep(0.01)
                time.sleep(stop[1])
                (os.killpg if group else os.kill)(p.pid, stop[0])
            code, ended = p.wait(), time.monotonic()
            left, later = session(p.pid), None
            os.set_blocking(r, False)
            while time.monotonic() < ended + 15:
                if later is None and time.monotonic() > ended + 1.5:
                    later = session(p.pid)
                try:
                    if os.read(r, 1) == b"":
                        break
                except BlockingIOError:
                    time.sleep(0.01)
            late = time.monotonic() - ended
            os.close(r)
            out.seek(0), err.seek(0)
            said, wrong = out.read(), err.read()
        if session(p.pid):
            os.killpg(p.pid, signal.SIGKILL)
        return Ran(code, plain(said), plain(LINE.sub("", wrong)), tuple(l.rstrip("\n") for l in LINE.findall(wrong)), tuple(left), tuple(later or ()), late)


def hangup(err: str) -> str:
    """Without bash's remark that a child was hung up: whether the script still gets to it is a race, in the landed script too (5 of 8 runs each)."""
    return re.sub(r".*\bHangup\b.*\n", "", err)


class Tally:
    def __init__(self) -> None:
        self.good = self.all = 0

    def expect(self, name: str, ok: bool, detail: object = "") -> None:
        self.good, self.all = self.good + ok, self.all + 1
        print(("ok      " if ok else "WRONG   ") + name + ("" if ok else f"\n{str(detail)[:3000]}"), flush=True)


def alike(a: Ran, b: Ran) -> bool:
    return (a.code, a.out, a.err) == (b.code, b.out, b.err)


SPIN: Final = "timeout 4 sha256sum /dev/zero || :"
ON: Final = "case $1 in src/Kics/Examples.agda) {};; esac"       # at the first file alone


def faults() -> int:
    t, old = Tally(), landed()
    new = once(changed(old), "(tell $$ 60)", "(tell $$ 1)")
    long = "case $1 in src/Reuse.agda) head -c 600000 /dev/zero | tr '\\0' a; {} exit 42;; esac"
    same: list[tuple[str, str, int, str]] = [
        ("success", "", 0, "passed"),
        ("a file that should be accepted is refused", ON.format("echo no; exit 42"), 1, "the faulty generator is refused by its own replay"),
        ("a file that should be refused is accepted", "case $1 in src/Reuse.agda) exit 0;; esac", 1, "accept the faulty generator"),
        ("Agda is killed", ON.format("kill -9 $$"), 1, "is refused by its own replay"),
        ("a message of 600 kB, with the words that are asked for", long.format("echo ' has type Agrees twoOthersᴱ twoOthersᴸ observePair';"), 0, "passed"),
        ("a message of 600 kB, without them", long.format(""), 1, "but not for twoOthers"),
        ("a child that is silent for 4 s", ON.format("sleep 4"), 0, "passed"),
        ("a child that is silent for 4 s and then refuses", ON.format("sleep 4; exit 42"), 1, "is refused by its own replay"),
        ("a child that works for 4 s without a word", ON.format(SPIN), 0, "passed"),
        ("a child that leaves its own dead child unburied for 4 s", ON.format("perl -e 'fork or exit; sleep 4'"), 0, "passed"),
    ]
    told: dict[str, tuple[str, ...]] = {}
    for name, do, code, says in same:
        a, b = run(old, do), run(new, do)
        told[name] = b.told
        t.expect(f"{name}: exit {code}, and the same words", a.code == code and says in a.out + a.err and alike(a, b), (a, b))
        t.expect("    nothing is left of it, and nobody waits for its output", not b.left and b.late < 0.5 and not a.told, b)
    asleep, busy = (told[f"a child that {w}"] for w in ("is silent for 4 s", "works for 4 s without a word"))
    unburied = told["a child that leaves its own dead child unburied for 4 s"]
    for name, lines in (("asleep", asleep), ("busy", busy), ("beside a dead process", unburied)):
        t.expect(f"{len(lines)} lines {"" if "dead" in name else "while it is "}{name}, such as: {lines[1] if len(lines) > 1 else lines}", 2 <= len(lines) <= 6 and all("1 modules finished" in l and "Examples.agda" in l for l in lines), lines)
    used = [[int(m) for l in ls for m in re.findall(r"; \w+ (\d+) s in", l)] for ls in (asleep, busy)]
    t.expect(f"the two differ in the processor time that they name: {sum(used[0])} and {sum(used[1])} s", sum(used[0]) == 0 and sum(used[1]) >= 2, told)
    counted = [int(l.split(" s: ")[1].split()[0]) for l in run(new, "sleep 1.5").told]
    t.expect(f"the files that are finished are counted on: {counted}", counted == sorted(counted) and {1, 2, 3} <= set(counted), counted)

    # It is stopped, as by GitHub's runner or by hand.
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGKILL):
        for group in (False, True):
            a, b = (run(s, ON.format("sleep 4"), stop=(sig, 2), group=group) for s in (old, new))
            t.expect(f"{sig.name} to {'all of it' if group else 'the script alone'}: exit {a.code} as before; 1.5 s later {len(a.later)} and {len(b.later)} processes are left",
                     (a.code, a.out, hangup(a.err)) == (b.code, b.out, hangup(b.err)) and len(b.later) == len(a.later), (a, b))
            t.expect(f"    and nobody holds its output for longer than {max(a.late, 1.5):.1f} s", b.late < a.late + 1.5, (a.late, b))

    # The reporter itself fails. That must not decide anything.
    for name, edit in (("it is killed at once", ("  exec >&2; set +eu\n", "  kill -9 $BASHPID\n")), ("it ends with an error", ("  exec >&2; set +eu\n", "  exit 7\n")), ("it is never there", (">(tell $$ 1)", ">(:)")),
                       ("it stops at a fault of its own", ("    work=\n", "    work=$((1 / 0))\n")), ("it is stuck", ("    work=\n", "    read -r _\n"))):
        for what, do, code in (("a good study passes", "", 0), ("a bad one fails", ON.format("sleep 2; exit 42"), 1)):
            a, b = run(old, do), run(once(new, *edit), do)
            t.expect(f"{name}: {what}, and nothing is left", a.code == b.code == code and a.out == b.out and a.err in b.err and not b.left and b.late < 0.5, (a, b))

    # And would the trial see it, if it did? Three changes that are wrong.
    bad = ON.format("exit 42")
    m = run(once(new, 'rm -rf "$tmp"\' EXIT; fi', 'rm -rf "$tmp"; exit 0\' EXIT; fi'), bad)
    t.expect("control: an end that hides the failure is seen", not alike(run(old, bad), m), m)
    alone = [run(x, ON.format("sleep 4"), stop=(signal.SIGKILL, 2)) for x in (old, once(new, '    [ "${parent[$BASHPID]:-}" = "$main" ] || return 0\n', ""))]
    t.expect(f"control: a reporter that doesn't miss its script is seen: {len(alone[0].later)} and {len(alone[1].later)} processes are left", len(alone[1].later) > len(alone[0].later), alone)
    m = run(once(new, "exec >&2; set +eu", "set +eu"), ON.format("sleep 2"))
    t.expect("control: lines on standard output are seen", not alike(run(old, ON.format("sleep 2")), m), m)
    print(f"{t.good} of {t.all} as expected")
    return 0 if t.good == t.all else 1


# --- The real parts --------------------------------------------------------------------------------------------------------------------------------

PARTS: Final = ("routes", "clients", "generator")


def real(place: Path) -> int:
    t, old = Tally(), landed()
    new = once(changed(old), "(tell $$ 60)", "(tell $$ 20)")
    place.mkdir(parents=True, exist_ok=True)
    wrong = "sed -i 's/exhausted/withheld/' expected/answers.txt"
    for name, edit, code in (("as it is", "", 0), ("with a wrong line in the expected answers", wrong, 1)):
        found: list[tuple[int, list[str], str]] = []
        for which, script in (("landed", old), ("changed", new)):
            with tempfile.TemporaryDirectory(prefix="caf25-") as d:
                packed = subprocess.run(["git", "-C", AGDA.parent, "archive", "HEAD", "agda"], capture_output=True, check=True).stdout
                subprocess.run(["tar", "x", "-C", d], input=packed, check=True)
                (Path(d) / CHECK).write_text(script, encoding="utf-8")
                if edit:
                    before = (Path(d) / "agda/expected/answers.txt").read_bytes()
                    subprocess.run(["bash", "-c", edit], cwd=Path(d) / "agda", check=True)
                    assert (Path(d) / "agda/expected/answers.txt").read_bytes() != before
                env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_TOOLCHAIN"}
                start = time.monotonic()
                r = subprocess.run([Path(d) / CHECK, *(PARTS if not edit else PARTS[:1])], env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
                seconds = time.monotonic() - start
            told = [l.rstrip("\n") for l in LINE.findall(r.stderr)]
            (place / f"{'good' if not edit else 'bad'}-{which}.txt").write_text(f"exit {r.returncode} after {seconds:.0f} s\n--- out\n{r.stdout}--- err\n{r.stderr}", encoding="utf-8")
            # The parts run at the same time, so their lines come in any order. Nix's own words before the script aren't compared.
            found.append((r.returncode, sorted(plain(r.stdout).splitlines()), "\n".join(l for l in sorted(plain(LINE.sub("", r.stderr)).splitlines()) if l.startswith("agda check"))))
            print(f"{name}, {which}: exit {r.returncode} after {seconds:.0f} s, {len(told)} lines of progress", flush=True)
        t.expect(f"{name}: exit {code} for both, and the same lines", found[0][0] == code and found[0] == found[1], found)
    print(f"{t.good} of {t.all} as expected")
    return 0 if t.good == t.all else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"patch": patch, "faults": faults}
    for c in commands:
        sub.add_parser(c)
    sub.add_parser("real").add_argument("place", type=Path)
    a = ap.parse_args()
    return real(a.place) if a.command == "real" else commands[a.command]()


if __name__ == "__main__":
    sys.exit(main())
