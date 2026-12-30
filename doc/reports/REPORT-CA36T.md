# Report: step CA36T (one meaning of the rows through many stops)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36T in `doc/TASK-AGDA-CA36.md` (PR 1571) · Joins [CA36I](REPORT-CA36I.md) and [CA36J](REPORT-CA36J.md) · Trace [`doc/trace/CA36T.md`](../trace/CA36T.md) · Base `36afec8374f7b6b662b882248d63123eb1c74846` · Sources [`agda/clients/CA36T/`](../../agda/clients/CA36T), [`agda/test/refused/CA36T/`](../../agda/test/refused/CA36T), [`agda/ca36t/`](../../agda/ca36t)

## 1. Answer

**With CA36I's envelope, a search that was stopped any number of times has one meaning, also if some of the processes belong to changed programs.** Whoever has the last text and the rows on the screen can read all of them.

`History` describes what a user has after any number of processes, each with a policy of its own. For every history, any queries whose answers are pairs of numbers, and any stores, pages and calls:

| Proved | Name |
| --- | --- |
| **All processes wrote in the layout of the first one. The last text names it. The reader of that text gets from the whole screen the rows, in order, of one search that never stopped. The last status is also that of this search** | `one-meaning` |
| **A process that has another layout, and refuses others, gives no page and no text**, at any point of a history | `no-page` |
| After that, a program with the first layout goes on from the text that the user still has | `original-goes-on` |
| So does any program that keeps the layout of a text | `keeper-goes-on` |
| If a process gave a text to store, then the text it opened wasn't too long and the calls were enough. For any queries of `Saved` | `a-text-tells` |

**The last line makes CA36J's rules simpler.** A user doesn't have to compare numbers. If a process answered and gave a text, that step was right.

## 2. An example

Bounds 1 and 1, target 4. The program that was changed in the middle writes `z` first.

| Process | Program | Reply |
| --- | --- | --- |
| 1 | Original | `\| 10 cut` and a text |
| 2 | Changed, refuses other layouts | `other layout: sum first` |
| 3 | Original, with the text of process 1 | `0,1 \| 20 cut` and a text |
| 4 | Changed, keeps the layout of a text | `\| 20 cut` and a text |
| 5 | Original | `2,0 \| 40 exhausted` and a text |

`Controls` computes each reply in Agda. `history` is such a history with every premise computed, and `from-before` is one that begins with a text without an envelope.

## 3. What a history doesn't contain

Three files must be refused:

- `ChangedMiddle`: the changed program that refuses other layouts, as a step of a history.
- `NoText`: a process with 19 calls for 20, as a step of a history.
- `WrongAnswer`: old rows with `z` first, and a program that takes old texts as written with the sum first.

## 4. Compiled

Five programs were compiled from the original sources and four changed copies: fields swapped, fields swapped with names, another search, and a landed client with its fields swapped.

- **300 searches, with up to 20 processes in one, without those that refused.** 2,262 processes went on, 714 of them in a program with another layout. 225 searches were written by several programs. The reader of the last text got the rows in order for all 300. They were compared with an account that knows only the bounds.
- **2,508 processes refused,** each for the expected reason and without a page: 1,910 for the layout and 598 for another search. The text from before then worked in another process.
- **171 searches began with the landed client,** and 156 of them moved to the envelope after one to five parts.
- **The control:** the same with landed clients, one of them changed. In 26 of 100 searches the changed client wrote rows, and 22 screens were wrong. Nothing was refused. In the other 4 the two fields of each such row are equal, so swapping them changes nothing.

Bounds 20 and 20, target 60:

| Stops | Way | All processes, ms: median (range) | Allocated, MB | Largest live data, MB |
| ---: | --- | ---: | ---: | ---: |
| 0 | Landed | 231 (225-262) | 403.4 | 0.61 |
| 0 | Envelope | 233 (228-269) | 403.5 | 0.61 |
| 8 | Landed | 1244 (1189-1601) | 2283.5 | 0.61 |
| 8 | Envelope | 1225 (1141-1301) | 2283.6 | 0.61 |

The envelope makes no difference that can be seen. The cost of eight stops is that of CA36J. Raw samples in [`raw.csv`](../../agda/ca36t/raw.csv).

## 5. Limits

- For a history that moves from old texts, the user says in which layout the old rows stand on the screen. The proof uses it and nothing can confirm it.
- `one-meaning` is about the last text of a history. An older text repeats rows, as in CA36J, and no process notices.
- The screen is a list of signs. CA36I's limits about strings and lines hold here too.
- Two searches with two prints are kept apart by the print, which is computed and not proved to be different.
- Agda's compiler, GHC and the Python account are trusted for section 4 only.

## 6. A proposal for moving, not adopted

This section is a proposal for Tim. Nothing in this step installs it, and `Saved`, its format, `Saved.Driver` and the guide are as they were.

**What would be offered.** A layer beside `Saved.Driver`: `Layouts`, `Envelope`, `Frozen` and the general part of `Program` of CA36I, under a shared name. The theorems are those of CA36I and this step. The driver's own `Client` stays for programs that never change.

**How an application moves:**

1. It says in which published layout its rows are written today. If there is none, a layout with a new number is added first.
2. It gives a policy with `if-untagged = taken-as` that layout, and keeps `now` as it is. Rows look the same as before. Old texts go on, and each new text gets an envelope. `moved` and `one-meaning` cover this.
3. Only later does it change `now`, with `keep-theirs` for searches that are under way.
4. When no old text is left, it changes `if-untagged` to `refuse-untagged`.

**What must not happen:** steps 2 and 3 in one release with the new layout in `taken-as`. Then old rows are read in the wrong way, and nothing notices. This is the one place that relies on a person.

**Going back:** a landed client refuses a text with an envelope, `other format`. The text inside is unchanged, so without its first three numbers it works again.

**The choice for Tim:** offer this layer by name, or keep the rule that a client's `parts` never change while searches are stored. The first costs a shared interface that has to stay stable, and layouts for each kind of answer. The second costs nothing today, and a mistake shows no error. **I recommend the layer as soon as an application stores searches beyond one release, and the rule until then.** No such application is known today.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the two modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36t/run.py check'`, then `measure agda/ca36t` | As in section 4, output in [`recorded.txt`](../../agda/ca36t/recorded.txt) and [`times.txt`](../../agda/ca36t/times.txt). By hand, not in CI |
| `mypy --strict agda/ca36t/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca36t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 36afec8374f7b6b662b882248d63123eb1c74846` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
