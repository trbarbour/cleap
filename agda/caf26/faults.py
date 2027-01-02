"""Exercise the landed evidence reader and reporter using only disposable inputs."""
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

AGDA = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path[:0] = [str(AGDA / name) for name in ("caf3", "caf25")]
import shares
import trial


def fourth():
    # Synthetic, closed evidence with one project module per share.
    parts = []
    for i in range(1, 5):
        name = f"Example{i}"
        path = f"clients/{name}.agda"
        lines = ("caf3-evidence-1", "core-builtin\tAgda.Builtin.Nat",
                 f"root\t{path}\t{name}", f"module\t{name}\tProject\t$PILOT/{path}", "end\t4")
        parts.append(shares.Collected(i, "commit", "tree", "tools", (path,), 0, "\n".join(lines) + "\n", ""))
    roots = tuple(r.roots for r in parts)

    def read(rows):
        with tempfile.TemporaryDirectory() as d:
            records = []
            for row in rows:
                file = Path(d) / str(row.share)
                file.write_text(row.text())
                records.append(shares.read_collected(file))
            return shares.believed(("commit", "tree"), roots, lambda: "tools", records)

    assert len(read(parts).roots) == 4
    print("complete: four roots")
    for defect, last, why in [
        ("missing", [], "not one of each"),
        ("commit", [replace(parts[-1], commit="old")], "share 4 was collected from another commit"),
        ("tree", [replace(parts[-1], tree="old")], "share 4 was collected from another commit"),
        ("roots", [replace(parts[-1], roots=parts[0].roots)], "share 4 was collected for other roots"),
        ("tools", [replace(parts[-1], toolchain="old")], "share 4 was collected with another toolchain"),
        ("payload", [replace(parts[-1], out=parts[0].out)], "share 4: the evidence is about other roots"),
    ]:
        try:
            read(parts[:3] + last)
        except shares.NoVerdict as error:
            assert why in str(error), error
            print(defect, error)
        else:
            raise AssertionError(defect)


def reporter():
    source = (AGDA / "scripts/check.sh").read_text()
    killed = trial.once(source, "  exec >&2; set +eu\n", "  kill -9 $BASHPID\n")
    for study, action, expected in (("good", "", 0), ("bad", trial.ON.format("exit 42"), 1)):
        before, after = (trial.run(script, action) for script in (source, killed))
        assert before.code == after.code == expected and before.out == after.out
        assert before.err in after.err and not after.left and after.late < 0.5
        print(study, "exit", after.code, "with or without reporter, no child left")


if __name__ == "__main__":
    fourth()
    reporter()
