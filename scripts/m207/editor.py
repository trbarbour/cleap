#!/usr/bin/env python3
"""Step M207: what an editor gets at long evidence from `#m203_one`, against `#m203_before`. It is step M195's editor.py with other commands: `before` is `#m203_before`, `now` is `#m203_one`, and `blind` is a control that has to differ. The arguments and the exit code are the same."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m195"))
import editor  # noqa: E402

if __name__ == "__main__":
    editor.COMMANDS.update({"before": "#m203_before", "now": "#m203_one"})
    sys.exit(editor.main())
