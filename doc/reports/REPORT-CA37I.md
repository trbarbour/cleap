# Report: step CA37I (row layouts across releases, forward and back)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37I in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36I](REPORT-CA36I.md) and [CA36T](REPORT-CA36T.md), both unchanged · Trace [`doc/trace/CA37I.md`](../trace/CA37I.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37I/`](../../agda/clients/CA37I), [`agda/test/refused/CA37I/`](../../agda/test/refused/CA37I), [`agda/ca37i/`](../../agda/ca37i)

A study. Tim chose on 31 December to keep the rule "don't change how rows are written while searches are stored", so nothing here is offered for adoption.

## 1. Answer

**An application can change its row layout and go back to the landed client, with one check on the way back.** The text may lose its envelope only if the envelope names the layout that the landed client writes.

- **With the check, the screen always has one meaning,** through any number of releases forward and back.
- **Without it, the landed client goes on, prints the right rows in its own layout, and notices nothing.** The screen then has rows in two layouts, and usually nobody can read it.

## 2. The adapter

It is for one landed client, `CA35I.Program`, and has two parts: policies for CA36I's program, and `hand-over` for texts on the way back.

| Release | Writes new searches | Text of another layout | Text without an envelope |
| --- | --- | --- | --- |
| 1, the landed client | Sum first, no envelope | | Its own |
| 2 | Sum first | Goes on in that layout | Declared as sum first |
| 3 | `z` first | Goes on in that layout | Declared as sum first |
| 2, strict | Sum first | Refuses | Declared as sum first |
| 3, strict | `z` first | Refuses | Refuses |

`hand-over old text` gives the text inside, or says why the text is held back. `strip` always gives the text inside and is here only for comparison.

## 3. What is proved

For any queries whose answers are pairs of numbers, and any stores, pages and calls. `Life` is what a user has after processes of the landed client and of later releases, in any order. A later release may refuse texts without an envelope or declare them to be what they are (`Honest`).

| Proved | Name |
| --- | --- |
| **A reader who knows the last text, the screen and the layout of release 1 gets the rows, in order, of one search that never stopped.** The last status is also right | `Releases.one-reading` |
| **If a text is handed over, the whole screen is in the layout of release 1**, and the text is that of a search of CA36J | `handed-right` |
| After that, release 1 goes on if it gets enough calls | `back-and-on` |
| A text in another layout is held back, and the answer names the layout | `held-back` |

For a stripped text and the other bare layout, where A are the rows before the change and B those after it:

| Proved | Name |
| --- | --- |
| **The reader of the first layout is right exactly if both numbers are equal in every row of B** | `Mixing.right-before` |
| **The reader of the other layout is right exactly if they are equal in every row of A** | `right-after` |
| Both readers always read something: swapped rows look like rows | `read-before`, `read-after` |
| The same for any history of CA36T whose text was stripped. The rows that the program found are right, only the screen isn't | `stripping`, `read-anyway` |
| For any two layouts, also with names: the first reader is right only if B looks the same in both | `any-mixture` |

**So an unchecked rollback can look right for a while.** With bounds 3 and 2 and target 9 the rows are `2,2` and then `4,1`. After the first row the screen is the same in both layouts. The next row makes it wrong for a reader who goes by the layout of the beginning (`Controls.hides`).

**A text whose layout nobody knows can't be moved.** CA36I proves that nothing in the text tells its layout (`nothing-tells`). Only a declaration helps, or the refusal of release 3, strict.

## 4. The compatibility table

As the compiled programs reply:

| | No envelope | Sum first | `z` first | Unknown code | Other version |
| --- | --- | --- | --- | --- | --- |
| Release 1 | Goes on | Other format | Other format | Other format | Other format |
| Release 2 | Goes on, sum first | Goes on, sum first | Goes on, `z` first | Refused | Refused |
| Release 3 | Goes on, sum first | Goes on, sum first | Goes on, `z` first | Refused | Refused |
| Release 2, strict | Goes on, sum first | Goes on, sum first | Refused | Refused | Refused |
| Release 3, strict | Refused | Refused | Goes on, `z` first | Refused | Refused |
| Back to release 1, with the check | Given | Given | **Held** | Held | Held |
| Back to release 1, stripped | Given | Given | **Given, and wrong** | As it was | As it was |

**Going back from release 3 to release 2 works for every text, but only if release 2 already goes on in other layouts.** A strict release 2 refuses the searches that release 3 began. So this policy has to be there one release before it is needed.

## 5. Compiled

- **400 searches, with up to 19 processes each that gave a page.** The release was chosen at random before each process. 2,734 processes went on, 2,194 of them right after a change of release. Every reply was as expected, and the reader got the rows in order for all 400. They were compared with an account that knows only the bounds.
- **On the way back** 295 envelopes were taken off, and 325 texts were held.
- **Failed processes in between:** 1,081 refusals, and 365 with one call too few. None gave a page or a text, and the text from before still worked.
- **The control:** 200 searches of release 3 whose text was stripped for release 1 between two rows. Nothing was refused. In 110 no reader is right, in 54 only the reader of release 3, and in 36 only the reader of release 1. Each case is the one that `Mixing` says.

Eight stops, bounds 20 and 20, target 60:

| Way | Processes | All, ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: | ---: |
| Release 1 only | 9 | 1260 (1129-1402) | 2283.5 | 0.61 |
| Releases 1, 2 and 3 in turn, with the check | 11 | 1201 (1158-1412) | 2283.8 | 0.61 |

The ranges overlap, so no difference can be seen. The two more processes are checks. Raw samples in [`raw.csv`](../../agda/ca37i/raw.csv).

## 6. The least that an application would need

A proposal for the day when one stores searches across releases. Not adopted.

1. **Release 2:** the envelope, with the layout unchanged. It declares old texts, and it goes on in other layouts. Nobody sees a difference.
2. **Release 3:** the new layout for new searches. All else stays.
3. **Going back to release 2** needs nothing. **Going back to release 1** needs `hand-over` on each stored text. Those that are held wait for release 2 or 3, or the search is started again.
4. No shared interface changes. The adapter is `Handing`, a module of 34 lines with `strip`, and one policy for each release.

## 7. Limits

- `Honest` is a premise. If a release declares old texts wrongly, their rows are misread, and nothing notices. `Dishonest` is refused only because the layout of release 1 is stated.
- The theorems are about signs. That the landed client writes its rows with the signs of the layout "sum first" is tested in section 5, and not proved, because it writes numbers with a function of Agda's runtime.
- `Life` goes on from the last text. An older text repeats rows, as in CA36J. CA37J is about that.
- Rows are pairs of numbers.
- Agda's compiler, GHC and the Python account are trusted for sections 4 and 5 only.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37i/run.py check'`, then `measure agda/ca37i` | As in sections 4 and 5, output in [`recorded.txt`](../../agda/ca37i/recorded.txt) and [`times.txt`](../../agda/ca37i/times.txt). By hand, not in CI |
| `mypy --strict agda/ca37i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca37i/roots.txt)`, in two parts | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84b871aaf2d4d1d959928b16f54725d6b1` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. The only assumption left to a user is `Honest`.
