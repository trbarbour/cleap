"""Builds a disposable copy of the library in which every generator uses the trial walk of step I25.

    python3 scripts/i25/library.py /tmp/i25-library [--generators MODULE ...] [--commands COMMAND ...] [--off]

The repository isn't changed. A copy that exists is refreshed whole, except for its `.lake`. In the copy, the trial of `Cleap/Tests/I25Walk.lean` becomes a part of
`Cleap/Meta/Names.lean`, which every module with a `@[logic] def` imports, and is switched on everywhere. No module is
added, so the tests that pin lists of modules still hold. Each walk over a binding writes a line to `-walks.tsv` beside the
copy: module, proof, whether the walk closed the goal, lemmas, copies, and the goal. The output of the commands
(`lake build --wfail` unless others are given) is in `-output.txt` beside the copy. Then the walks are counted.

`--generators` names modules whose definitions keep the generators' own tactics: with the modules whose tests the
trial fails, the rest can be built, tested and audited. `--off` leaves the trial out, for the time of the same build
without it.
"""

import argparse
import collections
import os
import pathlib
import re
import shutil
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
# The file by which a copy is known as one.
MARK = ".i25-copy"


def replaced(text: str, old: str, new: str) -> str:
    """Replaces the one place where `old` stands."""
    count = text.count(old)
    if count != 1:
        raise SystemExit(f"{count} places instead of one: {old!r}")
    return text.replace(old, new)


def trial(log: pathlib.Path, generators: list[str]) -> str:
    """The trial's text, switched on for every module and logging each walk."""
    text = (ROOT / "Cleap/Tests/I25Walk.lean").read_text()
    text = replaced(text, "import Cleap.Meta.Lift\n", "")
    text = text.replace("@[scoped tactic", "@[tactic")
    start, end = text.index("namespace Counting"), text.index("end Counting")
    text = text[:start] + text[end + len("end Counting") :]
    modules = ", ".join(f"`{m}" for m in generators)
    text = replaced(
        text,
        "  evalTactic (← `(tactic| simp -zeta only",
        f"  if ([{modules}] : List Name).contains (← getMainModule) then throwUnsupportedSyntax\n"
        "  evalTactic (← `(tactic| simp -zeta only",
    )
    text = replaced(
        text,
        "  -- The recursion limit is met",
        f"""  visitsRef.set {{}}
  let shown ← ppExpr (← g.getType)
  let proof := match m with
    | .mono => "mono" | .good => "good" | .typed => "typed" | .alts => "alts" | .legal => "legal" | .keys => "keys"
  let log (outcome : String) : TacticM Unit := do
    let v ← visitsRef.get
    let goal := ((toString shown).replace "\\n" " ").take 700
    (← IO.FS.Handle.mk "{log}" .append).putStrLn
      s!"{{← getMainModule}}\\t{{proof}}\\t{{outcome}}\\t{{v.shared + v.framed}}\\t{{v.copied}}\\t{{goal}}"
  -- The recursion limit is met""",
    )
    text = replaced(text, "  if closed then replaceMainGoal []; return\n", '  if closed then log "closed"; replaceMainGoal []; return\n  log "returned"\n')
    text = replaced(
        text,
        "only [$rewrites,*]))\n  generatorsOwn m stx\n",
        'only [$rewrites,*]))\n  generatorsOwn m stx\n  log "proved by the generator\'s own"\n',
    )
    return f"\nsection I25Trial\n{text}\nend I25Trial\n"


def refresh(copy: pathlib.Path) -> None:
    """Makes `copy` the repository as it is now. Of an earlier copy only `.lake` stays, so that a build can reuse what has
    not changed; a directory that this script didn't make is refused."""
    if copy.exists():
        if not (copy / MARK).is_file():
            raise SystemExit(f"{copy} exists and is no copy made by this script")
        for entry in copy.iterdir():
            if entry.name in (".lake", MARK):
                continue
            if entry.is_dir() and not entry.is_symlink():
                shutil.rmtree(entry)
            else:
                entry.unlink()
        ignored = shutil.ignore_patterns(".git", ".lake")
    else:
        copy.mkdir(parents=True)
        (copy / MARK).touch()
        ignored = shutil.ignore_patterns(".git")
    shutil.copytree(ROOT, copy, symlinks=True, ignore=ignored, dirs_exist_ok=True)


def module_seconds(output: str) -> float:
    """The sum of the times that Lake prints beside each job, such as `(1.5s)`, `(971ms)`."""
    found = re.findall(r"Built .*\((?:(\d+)m)?([\d.]+)(ms|s)?\)$", output, flags=re.MULTILINE)
    return sum(60 * float(m or 0) + float(n) / (1000 if unit == "ms" else 1) for m, n, unit in found)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("copy", type=pathlib.Path)
    parser.add_argument("--generators", nargs="*", default=[])
    parser.add_argument("--commands", nargs="+", default=["lake build --wfail"])
    parser.add_argument("--off", action="store_true")
    args = parser.parse_args()
    copy: pathlib.Path = args.copy.resolve()
    if copy.is_relative_to(ROOT):
        raise SystemExit("the copy must be outside the repository")
    walks = copy.with_name(copy.name + "-walks.tsv")
    output = copy.with_name(copy.name + "-output.txt")
    refresh(copy)
    # The step's own modules would declare the trial a second time.
    for own in ("I25Walk", "I25Binding"):
        (copy / f"Cleap/Tests/{own}.lean").unlink()
        (copy / f"Audit/examples/Cleap.Tests.{own}.entry").unlink()
    # The build writes the other lists from the entry files that the copy has (step I43).
    lists = ("CleapTests", "Cleap/Bridge/E3CompanyV5", "Cleap/Bridge/E3CompanyV7")
    for name in lists:
        listing = copy / f"{name}.lean"
        lines = (ROOT / f"{name}.lean").read_text().splitlines(keepends=True)
        listing.write_text("".join(line for line in lines if "Cleap.Tests.I25" not in line))
    names = copy / "Cleap/Meta/Names.lean"
    text = names.read_text()
    # After the module's own text, so that its opened names don't change.
    if not args.off:
        names.write_text(text + trial(walks, args.generators))
    walks.unlink(missing_ok=True)
    # A build from the sources: a cached result would hide the trial.
    env = {**os.environ, "LAKE_ARTIFACT_CACHE": "false"}
    with output.open("w") as out:
        for command in args.commands:
            start = time.monotonic()
            code = subprocess.run(command.split(), cwd=copy, stdout=out, stderr=subprocess.STDOUT, env=env, check=False)
            print(f"{command}: exit code {code.returncode}, {time.monotonic() - start:.0f} s", flush=True)
    print(f"output in {output}")
    print(f"sum of the build times of the modules: {module_seconds(output.read_text()):.0f} s")
    if args.off:
        return
    counts: collections.Counter[tuple[str, str]] = collections.Counter()
    copies = 0
    for line in walks.read_text().splitlines():
        _, proof, outcome, _, copied, _ = line.split("\t", 5)
        counts[proof, outcome] += 1
        copies += int(copied) if outcome == "closed" else 0
    for (proof, outcome), count in sorted(counts.items()):
        print(f"{proof}\t{outcome}\t{count}")
    print(f"values copied in the closed walks\t{copies}")


if __name__ == "__main__":
    main()
