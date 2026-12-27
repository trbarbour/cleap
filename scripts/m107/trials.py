"""Step M107: the command with each repair, as modules of its own with commands of their own names.

    python3 -B scripts/m107/trials.py

writes scripts/m107/.lake/trials/Trial/<Name>.lean from `Cleap/Bridge/M19Confirm.lean` and the patches, both as they were at BASE (step M107A has adopted `Narrow` since), and .lake/trials/Again/<Name><Tests>.lean, the command's own
test modules with the copy in the command's place. Nothing in the tree is changed. The copies differ from the command in the patch, the name space and the command's
own word, and an edit that finds nothing to change is an error.
"""

import subprocess
import tempfile
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
ROOT: Final = HERE.parent.parent
BASE: Final = "99c108b0"
SOURCE: Final = Path("Cleap/Bridge/M19Confirm.lean")

# The copy's name, and its patch.
TRIALS: Final[dict[str, Path | None]] = {
    "Now": None,
    "Depth": ROOT / "scripts/m98/depth.patch",
    "Reading": HERE / "reading.patch",
    "Place": HERE / "place.patch",
    "Numbers": HERE / "numbers.patch",
    "Narrow": HERE / "narrow.patch",
}

# The modules that hold the command's own tests: both scopes, wrong, borrowed and disabled evidence, rollback, retry and record.
TESTS: Final = [Path("Cleap/Bridge/M48ConfirmTests.lean"), Path("Cleap/Bridge/M98Tests.lean")]


def at_base(path: Path) -> str:
    return subprocess.run(["git", "show", f"{BASE}:{path}"], cwd=ROOT, check=True, capture_output=True, encoding="utf-8").stdout


def patched(patch: Path | None) -> str:
    """The command's module with a patch, made in a directory of its own."""
    text = at_base(SOURCE)
    if patch is None:
        return text
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / SOURCE
        copy.parent.mkdir(parents=True)
        copy.write_text(text, encoding="utf-8")
        subprocess.run(["git", "apply", str(patch)], cwd=tmp, check=True)
        out = copy.read_text(encoding="utf-8")
    assert out != text, f"{patch} changed nothing"
    return out


def renamed(text: str, name: str) -> str:
    edits = [
        ("namespace Cleap.Bridge.M19Confirm\n", f"namespace Trial.{name}\n\nopen Cleap.Bridge\n"),
        ("end Cleap.Bridge.M19Confirm\n", f"end Trial.{name}\n"),
        ('"#logic_neg_confirm " term', f'"#confirm_{name.lower()} " term'),
    ]
    for old, new in edits:
        assert text.count(old) == 1, f"{old!r} occurs {text.count(old)} times"
        text = text.replace(old, new)
    return text


def again(test: Path, name: str) -> str:
    """A test module of the command, about the copy. What it expects isn't changed."""
    text = at_base(test)
    assert "import Cleap.Bridge.M19Confirm\n" in text and "\n#logic_neg_confirm (" in text
    text = text.replace("import Cleap.Bridge.M19Confirm\n", f"import Trial.{name}\n")
    text = text.replace("Cleap.Bridge.M19Confirm.elab", f"Trial.{name}.elab")
    return text.replace("\n#logic_neg_confirm ", f"\n#confirm_{name.lower()} ")


def write(target: Path, text: str) -> None:
    """Writes only what changed, so that a second build has nothing to do."""
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_text(encoding="utf-8") != text:
        target.write_text(text, encoding="utf-8")


def main() -> None:
    out = HERE / ".lake/trials"
    for name, patch in TRIALS.items():
        write(out / f"Trial/{name}.lean", renamed(patched(patch), name))
        for test in TESTS:
            write(out / f"Again/{name}{test.stem}.lean", again(test, name))
    print(f"{len(TRIALS)} copies, each with {len(TESTS)} test modules, in {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
