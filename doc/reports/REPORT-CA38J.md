# Report: step CA38J (reading back what was displayed)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38J in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA36I](REPORT-CA36I.md) and [CA37T](REPORT-CA37T.md), both unchanged · Trace [`doc/trace/CA38J.md`](../trace/CA38J.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38J/`](../../agda/clients/CA38J), [`agda/test/refused/CA38J/`](../../agda/test/refused/CA38J), [`agda/ca38j/`](../../agda/ca38j)

A study. Tim's rule of 31 December stays: how rows are written doesn't change while searches are stored. Nothing here is offered for adoption.

## 1. Answer

**In a fixed layout, everything that CA37T's program displays can be read back from its characters,** with rows, transition number and status.

- **After a cut at any character,** all lines that ended are read, and nothing else. What follows the last end of a line is given back as it is.
- **A complete line that isn't written in exactly the displayed form is refused.** The lines before it are kept.
- **The string boundary is three facts** about Agda's primitive strings. Agda has no laws for them, so they are premises here. The rest is proved.
- **Correct form isn't correct content.** A repeated line, a changed digit, another layout and another search are read without any notice (section 4).

## 2. The reader

| Line | Example |
| --- | --- |
| Page | `0,1 2,0 \| 40 exhausted` |
| Answer to a call, or the end | `there`, `missing 30`, `no such number` |
| Text | `1.1.4194...` |
| Remark | `no text`, `not the latest text`, and 17 more, each word for word |

`read-line` guesses what a line says, prints that again in the same layout, and accepts it only if all characters are the same. So leading zeros, a second space and a bare row in a layout with names are refused without a rule for each. This is CA36I's principle for rows, now for whole lines.

`read-all` gives the lines read, in order, and then one of two things: an unfinished last line, or the first malformed one.

## 3. What is proved

For every layout of CA36I:

| Proved | Name in `LinesRight` |
| --- | --- |
| **What a line says is read back from it,** for any rows, number, status, text and remark | `line-back`, `number-back` |
| Any lines, one after the other, are read back | `all-back` |
| **After a cut at any character, the lines that ended are read, in order, and the rest has no end of a line** | `cut-anywhere` |
| **A line is read only if it has the displayed form, character code for character code** | `only-printed`, `refused-else` |
| What was read, printed again, and the rest are all the input | `all-accounted` |
| A malformed line doesn't harm the lines before it | `earlier-kept` |
| Two lines that look the same say the same | `one-display` |

**The string boundary.** `Printed.said-is` proves that the output of any command of `CA37T.Desk` has exactly the characters of `printed-all`, **if** these three hold (`Printed.Strings`):

1. the characters of two joined strings are those of the first and then those of the second;
2. a string made from the letters of rows or texts has these letters;
3. `primShowNat n` has the decimal digits of n, as CA22B writes them.

Agda computes each for closed strings, and has no proof for unknown ones (`StringsByComputation` is refused). No module claims that the three hold. They were tested for the compiled primitives with 104,000 numbers, up to 10^40. **"Code for code" is the other edge:** that equal codes are equal characters is a primitive in Agda, outside the modules that the audit trusts.

## 4. What the form can't tell

| Mistake | Read? | What could tell |
| --- | --- | --- |
| A line came twice, with rows | Yes | **Its number didn't grow.** A row needs a transition |
| A line came twice, without rows | Yes | Nothing. It is also harmless: no row and no number changes |
| A line is missing | Yes | Nothing in the transcript |
| One digit changed, in a row or the number | Yes | Nothing. Page lines have no check digits |
| Another layout, with bare rows | Yes, as other rows (`either-layout`) | Names in the rows, or a text with an envelope |
| Another search of the same kind | Yes | A text, by its check digits and query |
| A line of digits and points that isn't a stored text | Yes, as a text | `restart`, which checks it |

That any list of lines is read is a theorem (`all-back`). So no reader of this form can do better.

**The first row of the table is a cheap check for CA38T.** In the 13 repeated lines with rows that were tried, the number told each time. In the 24 without rows it never did, and nothing was wrong.

## 5. Compiled

- **42 transcripts of CA37T's program, cut after every character:** 11,331 cuts, 10,659 of them inside a line. They have pages with and without rows, refusals, a call too few and a line that isn't a request, in two layouts. Each account was the same as that of a reader written a second time with regular expressions. All rows were those of an account that knows only the bounds.
- **Damaged lines:** every character of seven lines changed, left out or added, in two layouts.

| Damage | Refused | Read as another line |
| --- | ---: | ---: |
| A character changed | 4,646 | 366 |
| A character left out | 142 | 28 |
| A character added | 4,892 | 540 |

**All 934 that were read differ only in their digits.** Everything else was noticed.

Time of the reader, with lines of two rows:

| Lines | Characters | ms: median (range) | Allocated, MB | Largest live data, MB |
| ---: | ---: | ---: | ---: | ---: |
| 2,000 | 42,403 | 16 (14-20) | 28.9 | 1.11 |
| 4,000 | 85,362 | 26 (25-34) | 58.2 | 2.18 |
| 8,000 | 174,272 | 47 (44-52) | 119.2 | 4.34 |
| 16,000 | 354,090 | 93 (92-107) | 242.7 | 8.80 |

These include 4.4 ms of startup. **Time and memory grow with the length.** The reader finds all ends of lines first, so it isn't for a transcript without end. Raw samples in [`raw.csv`](../../agda/ca38j/raw.csv). No bound is proved.

## 6. Limits

- Only what `CA37T.Desk` writes for the bundle queries is covered, with rows of two numbers. Its verdict on a text is no reply to a command, and isn't in the grammar.
- The layout has to be known. Inside one transcript it has to be the same.
- The step from characters to bytes, and the terminal or file between, aren't covered.
- Agda's compiler, GHC and the Python account are trusted for section 5 only.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one row changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38j/run.py check'`, then `measure agda/ca38j` | As in section 5, output in [`recorded.txt`](../../agda/ca38j/recorded.txt) and [`times.txt`](../../agda/ca38j/times.txt). By hand, not in CI |
| `mypy --strict agda/ca38j/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca38j/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. The unresolved assumptions are the three facts of section 3, for `Printed` only.
