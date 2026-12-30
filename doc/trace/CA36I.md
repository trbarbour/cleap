# Step CA36I: rows keep their meaning after a stop (30 December)

Source: `doc/TASK-AGDA-CA36.md` (PR 1571), CA36I. Report `doc/reports/REPORT-CA36I.md`. Base `001d878051e87f7514eb0b44309bd2989dde4260`. New files only, under `agda/clients/CA36I/`, `agda/test/refused/CA36I/` and `agda/ca36i/`, and the step's own `agda/caf3/inventory/CA36I.tsv`. `Saved`, CA35I, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA35I's swapped fields, reproduced on a copy | Part 3 of `run.py` | Its first change: the landed client goes on with swapped rows |
| An explicit versioned application envelope | `Envelope` | `EnvelopeRight`; parts 1 and 2 |
| The renderer bound to the program identity | `Bound` | `Controls.bound-goes-on`, `bound-refuses`; `OtherDisplay` refused; part 3 |
| A finite family of row schemas, display and interpretation derived together | `Layouts`: `Layout`, `shown`, `understood` | `LayoutsRight.read-back`, `only-shown`, `letters-back` |
| Agreement on accepted continuations | `Sessions.one-layout`, `one-reading` | Part 1 |
| A tag alone can't establish that a renderer obeys it | `App` has no field for a display | `Controls.tag-says-nothing` |
| A published number keeps its meaning | `Frozen`, imported by `Program` | `OtherCode` refused; part 3, second and third change |
| Swapped fields | `mismatch` | `swapped-refused`, `swapped-keeps`; `SwappedPage` refused; part 3 |
| Unchanged formatting | The number doesn't depend on code | Part 3, fourth change |
| A changed unrelated query | The print follows only code that is reached | Part 3, fifth change |
| Legacy untagged texts, with explicit handling | `Policy.if-untagged`, without a default | `look-saved`, `nothing-tells`, `legacy-refused`, `legacy-right`, `legacy-wrong`; part 1 |
| Mixed sessions | A reply carries its layout | Part 1: six programs, many searches in each process |
| `Saved` and the guide unchanged | An application layer | The inventory: new files only |
| Compatibility costs for Tim | Sections 4 and 8 of the report | |

## Audit of the roots

`Layouts`, `LayoutsRight`, `Envelope`, `EnvelopeRight`, `Sessions`, `Frozen` and `Bound` are verified core. `Program`, `Variants` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca36i/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA36I/` must fail, and no root imports them. `Controls` has the closed computations, and no other module but a refused file imports it.

## Decisions, and what was rejected

**The application gives a layout, and not a function with a tag.** A function could disagree with its tag, and only a test could find it. With a layout as data there is one place where rows are written, and it has a proved reader.

**The reader writes again and compares.** It turns signs into numbers leniently, and then takes the rows only if they look exactly like the input. So `only-shown` needs no grammar, and leading zeros need no rule. `CA22B` and `Saved.Header` do the same.

**The layout goes in front, before an unchanged text.** The rejected alternative was a field inside the text, which is a new format of `Saved`. A layout as one more number of the query (`numbers`) also works without an envelope, but changes the print, and so loses all old texts as the bound display does.

**No second check number.** The numbers of layouts are taken from those that give 0 with the front, so the landed check covers the envelope. The next free ones are 584, 662 and 740.

**The limit on the length counts the text inside.** Limits that callers use today stay right.

**`refuse-other` or `keep-theirs`, chosen by the caller.** Both are safe by `one-layout`. The first tells a user that the program has changed. The second lets old searches end as they began.

**`Frozen` is imported by the program,** though it only has proofs. Otherwise a program with a changed meaning could be built, and only the audit would notice.

**The print of the bound way is taken from `drawn`, which gives the display back.** The first attempt named the display without using it, and Agda's equality of functions then allowed any display. See section 4 of the report.

## Left open

Whether applications should store the envelope. The step proposes it only for programs that change while searches are stored, and after CA36T.
