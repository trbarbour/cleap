"""Lean modules from the lessons of search.rs (step REP206). Nothing trusts this program: the kernel checks what it writes.

    python3 scripts/rep206/write.py lessons.txt

It writes Cleap/Tests/REP206Lessons.lean, REP206Part0.lean and so on, and REP206Search.lean. The fixed list and the changes of names are those of
step REP205, so this is scripts/rep205/write.py with other names, and the modules use Cleap.Tests.REP205Start.
"""
import pathlib

CHANGES = [("REP205", "REP206"), ("rep205", "rep206"), ("Tests.REP206Start", "Tests.REP205Start"),
           ("numbers unpack)\n", "numbers unpack)\nopen REP205 (course more sets_right)\n")]
source = (pathlib.Path(__file__).resolve().parents[1] / "rep205/write.py").read_text()
for old, new in CHANGES:
    assert old in source, old
    source = source.replace(old, new)
exec(compile(source, __file__, "exec"))
