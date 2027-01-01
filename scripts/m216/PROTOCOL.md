# Step M216: where an editor's time goes, fixed before the counted runs

Base: main b89a8f2a. Step M207 measured 9.2 s after an edit of 13 exams, 4.3 s of it for what an editor shows. Its test file has the evidence, 147 thousand characters, **on one line**.

**Seen in trial runs, before this was written**: in Lean's process `findModuleRefs`, which collects the names for *go to definition* and *find uses*, took 1.9 s for 13 exams on one line and 0.05 s with a line break after each line of evidence. Lean counts a column by walking from the start of the line, for the two ends of each name. The server calls this function twice for a file. The notes of the evidence reader took 0.2 s.

**Hypothesis**: most of the 4.3 s is this count, and not the information itself. Then a line break removes it, and nothing is lost.

## Requests

- Step M207's three: 100 days, 10 exams, 13 exams.
- Held out, not run before: step M159's dense requests with seed `m216`. Density at a fixed length: 80 unknowns, 60 lines, 5, 25, 50 and 100 of 100 numbers not zero. Length at a fixed density: 80 unknowns, 25 of 100, 30 and 120 lines.

## Layouts and ways

- `one`: everything on one line. `lines`: a line break after each line of evidence. `narrow`: also after the first blank behind 100 characters.
- `now`: `#logic_neg_confirm`. `blind`: nothing for an editor. `hidden`: the reader's notes on syntax that Lean's search for names passes over. The last two have to lose information.

## 1. Parts, in Lean's process, in turns, five rounds after one that isn't counted

Parsing; reading the evidence without notes, and with them; the kernel's check; the walk over the information by Lean's `findReferences` and `findModuleRefs`; the same search with all columns counted in one pass over the text (`shared`), which has to find the same names, ranges and order. The counts of notes, names and characters too. **All notes are compared between the layouts**: place, term and elaborator.

**Expected**: 1. for 13 exams `findModuleRefs` takes at least ten times as long on one line as on lines. 2. `shared` finds the same, and takes at most a third of Lean's time on one line for 13 exams, though it is interpreted and Lean's is compiled. 3. at a fixed length the density changes `findModuleRefs` by less than a quarter for each character of the text.

## 2. Lean's server, as in step M195

At 60 places of the first and last line of evidence, with each word that occurs there, and 60 others: hover, its range, definition. Uses of each constructor. The six files of a request (`now` in three layouts, `blind` in two, `hidden` on one line) are open in one server, and take turns. Then the time from an edit to the end of the check, six edits each. Then: a wrong number in the middle (refused, and the same words in each layout), the right one again (accepted), and an edit that comes 300 ms after another, which has to end with the answer to the last. The first hover after an edit is timed too.

**Expected**: 4. hover, range and definition are the same at each place, and the uses too, for `now` in all layouts. 5. with 13 exams `lines` saves at least 80% of what `blind` saves on one line. 6. on `lines`, `now` is at most 0.6 s over `blind` with 13 exams. 7. no first hover is over 100 ms slower on `lines` than on one line. 8. `hidden` loses uses, and `blind` hovers.

**A change counts as good only if 4 holds in full.** Every median over 100 ms slower is named. No public command, guide or default changes here.

Budget: an hour and a half of a machine that does nothing else.
