#!/usr/bin/env python3
"""Step M203: what an editor gets at long evidence from `#m203_pieces`, against `#logic_neg_confirm`. It is step M195's editor.py with other commands: `before` is the public command, `now` is the one in pieces, and `blind` is a control that has to differ. The arguments and the exit code are the same."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m195"))
import editor  # noqa: E402

if __name__ == "__main__":
    editor.COMMANDS.update({"before": "#logic_neg_confirm", "now": "#m203_pieces"})
    sys.exit(editor.main())
