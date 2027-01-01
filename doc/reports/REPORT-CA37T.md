# Report: step CA37T (one owner through changing releases and restarts)

1 January 2027 · Claude for Timothy Barbour · Brief: CA37T in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA37I](REPORT-CA37I.md) and [CA37J](REPORT-CA37J.md), both unchanged · Trace [`doc/trace/CA37T.md`](../trace/CA37T.md) · Base `464081702d59badc3065e2cc0e5b19bd8c7f4da6` · Sources [`agda/clients/CA37T/`](../../agda/clients/CA37T), [`agda/test/refused/CA37T/`](../../agda/test/refused/CA37T), [`agda/ca37t/`](../../agda/ca37t)

A study. Tim chose on 31 December to keep the rule "don't change how rows are written while searches are stored", so nothing here is offered for adoption.

## 1. Answer

**CA37I's releases and CA37J's owner fit together.** The release may change before every command, forward or back. The screen keeps one layout, and its rows are those of one search that never stopped. A release that can't read the text changes nothing, and another release can go on.

**After a lost process, the number on the screen is what counts, not the text.** Each page ends with its number of transitions. `restart` takes any text that this search ever had and that number, and makes the right text for it. So an old text, or a page whose text was lost, leads to no row two times.

| A page was seen, and its text was lost (100 searches) | Wrong screens |
| --- | ---: |
| Go on from the last text that was seen | 100 |
| `restart` with the same text and the number on the screen | 0 |

## 2. The owner

| | |
| --- | --- |
| State | That of CA37J: nothing yet, or the latest text and its number |
| Release | The old one, which gets its text only from CA37I's `hand-over`, or a later one with a policy |
| Moves on | If the reply has a text |
| Stays | For CA37J's reasons, and if the release doesn't open the text |
| `restart limit text number` | Checks that the text belongs to this query, program and first limit, and keeps its layout. Then it makes the text of `number`, as `Saved.Header.save` does |

A text holds no rows. It says which search it is, where it stands and in which layout. Since the place comes from the screen, the text only has to answer the other two questions. Every text of the search gives the same answers.

## 3. What is proved

For any queries with rows of two numbers, any commands in any order, and any releases that are honest about texts without an envelope (CA37I's `Honest`):

| Proved | Name in `OwnerRight` |
| --- | --- |
| The commands that gave a text are a history of CA36J, and everything on the screen, failures too, is in one layout | `fine`, `fine-on` |
| **Whoever has the text, the screen and the old layout gets the rows, in order, of one search that never stopped, and its status** | `one-reading` |
| **A command that gives no text leaves the state as it was.** A failed migration is such a command | `failed-as-is` |
| The layout of a search stays, whatever release goes on with it | `same-layout-after` |
| **`restart` with any text of this search and the last number on the screen gives a state for which all of the above holds** | `restarted` |

After `restarted`, `fine-on` and `one-reading` apply to all further commands, also in further processes. There is no case for an older or a newer text, because the proof doesn't ask which one it is.

## 4. What a restart accepts

Bounds 1 and 1, target 4. The screen has `0,1 | 20 cut`. The rows are `0,1` and `2,0`.

| Given | Reply | Then on the screen |
| --- | --- | --- |
| The text of 20, of 10 or of 40, and 20 | Goes on | `0,1 2,0`, right |
| The text of another query | Not a text of this search | `0,1` |
| A text with another first limit | Not a text of this search | `0,1` |
| A text with one wrong symbol | Not a text of this search | `0,1` |
| The text of 20, and 99 | No such number | `0,1` |
| **The text of 20, and 10 by mistake** | **Goes on** | `0,1 0,1 2,0`, wrong |
| **The text of another search of the same query, with z first** | **Goes on** | `0,1 0,2`, wrong |

**The last two can't be noticed from what `restart` is given.** The text has check digits, and the number on the screen has none. And the screen doesn't name its layout. An application avoids both if it reads the number from the page that it stored, and keeps texts of different searches apart. `Controls.wrong-number` and `another-layout` record the two.

## 5. Compiled, in separate processes

**400 searches over 4,158 processes.** Each process performed one to four commands, each in one of five releases at random, and its output was cut at any line. The next one began with any text that the search ever had, seen or not.

| | |
| --- | ---: |
| Commands that went on | 5,113 |
| Commands that a release refused | 2,299 |
| Commands with too few calls | 1,249 |
| Commands that named another text of this search | 1,667 |
| Outputs that were cut | 2,313 |
| Of these, with a page seen and its text lost | 459 |
| Restarts from an older text, the text at that number, a newer one | 1,294, 2,113, 208 |

Every reply was that of the account, and each screen had at the end the rows of an account that knows only the bounds, in order. In 143 cases no text had been seen at all. Then the search has to begin again with an empty screen.

Nine pages, bounds 20 and 20, target 60:

| Way | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: |
| Landed client by hand, nine processes | 799 (793-809) | 2283.5 | 0.61 |
| Owner, releases 1, 2 and 3 in turn, one process | 754 (745-774) | 2282.5 | 0.61 |
| The same in nine processes, each with a restart | 807 (798-815) | 2284.3 | 0.61 |

**Neither the releases nor the restarts cost anything that matters.** All three make the same transitions for the same pages. Eight more processes take about 21 ms of the difference, at 2.6 ms (2.4 to 2.9) for a process that does nothing. Raw samples in [`raw.csv`](../../agda/ca37t/raw.csv). These are times of one compiled program, and no bound is proved for them.

## 6. Limits

- **One owner at a time.** Two owners with one screen aren't covered.
- **The proof's states are those after whole commands.** If the output of a command with several pages is cut between two pages, the screen is that of a command with fewer pages. That step is tested, in section 5, and not proved.
- The user keeps whole lines only. Half a line has to be thrown away.
- At least one text has to survive, and the old layout has to be known if it is a bare one.
- `Desk` reads commands as text. That part is tested, not proved.
- Agda's compiler, GHC and the Python account are trusted for the table of section 1 and for sections 4 and 5 only.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37t/run.py check'`, then `measure agda/ca37t` | As in sections 1, 4 and 5, output in [`recorded.txt`](../../agda/ca37t/recorded.txt) and [`times.txt`](../../agda/ca37t/times.txt). By hand, not in CI |
| `mypy --strict agda/ca37t/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca37t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 464081702d59badc3065e2cc0e5b19bd8c7f4da6` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
