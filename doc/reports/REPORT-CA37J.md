# Report: step CA37J (an owner that keeps the latest text)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37J in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36J](REPORT-CA36J.md) · Trace [`doc/trace/CA37J.md`](../trace/CA37J.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37J/`](../../agda/clients/CA37J), [`agda/test/refused/CA37J/`](../../agda/test/refused/CA37J), [`agda/ca37j/`](../../agda/ca37j)

## 1. Answer

**One small owner takes CA36J's rules off the user.** It keeps the latest text and the number of calls that this text needs. After any commands, good or bad, everything on the screen is one search that never stopped. No premise about texts or calls is left to the user.

- **A command that fails changes nothing,** and the owner can be used again.
- **An older text is noticed.** The landed client can't do that: it sees only a request, and an older text is a valid one.
- **It costs nothing that can be measured,** compared with keeping texts by hand.

## 2. The owner

| | |
| --- | --- |
| State | Nothing yet, or the latest text and its number of transitions |
| Command | Store, limit on the text, calls, the text that the user takes for the latest (or none), pages |
| Calls | As many as needed, or a number that the user gives, to limit the cost |
| Moves on | If the reply has a text |
| Stays | If the calls were too few, if the text is longer than the limit, or if the user named another text. In the last case nothing is run |

The number is also in the text (`number-in-text`). So the text alone would do as the state, and the number only saves reading it again.

## 3. What is proved

For any `Queries`, and any commands in any order:

| Proved | Name |
| --- | --- |
| **The commands that gave a text are a history of CA36J,** with the text and the number that the owner holds | `OwnerRight.always-a-history` |
| **All lines that the user ever saw, also those of failed commands, have the rows, in order, and the last status of one search that never stopped** | `whole-screen` |
| A command that gives no text leaves the owner as it was | `refused-as-is` |
| With calls as needed, and a limit that the text fits, there always is a text | `never-short`, `starts` |
| A text that isn't the latest one is refused, also if it is valid | `older-refused` |

And about texts that are kept by hand:

| Proved | Name |
| --- | --- |
| **Going on two times from one text with the same pages shows the same rows two times,** whatever the stores, limits and calls | `ByHand.twice`, `then-double` |
| Going on from the text of a page that nobody saw leaves out its rows | `lost-between` |
| An older text that equals the latest one is as good as it | `equal-is-latest` |

**The same number two times is no mistake.** A page with no rows, and a command with no page, can leave the number and the text as they were. Then the older text is the latest one. So the owner compares texts, and a number that didn't grow says nothing.

## 4. Which mistakes are noticed

Bounds 1 and 1, target 4, after the first row `0,1`. The rows are `0,1` and `2,0`.

| Mistake | Landed client, texts by hand | Then on the screen | Owner, if the user names the text | Owner, if not |
| --- | --- | --- | --- | --- |
| The request is repeated, since its reply was lost | **Goes on** | `0,1 0,1` | Not the latest text | Goes on with `2,0` |
| An older valid text | **Goes on** | `0,1 0,1 2,0` | Not the latest text | Goes on with `2,0` |
| The text of a page that nobody saw | **Goes on** | `0,1` | Not the latest text | Goes on with `2,0` |
| One call too few | `missing 1` | `0,1` | `missing 1` | `missing 1` |
| The text of another query | `other query` | `0,1` | Not the latest text | Goes on with `2,0` |
| One wrong symbol | `damaged` | `0,1` | Not the latest text | Goes on with `2,0` |

**The first three can't be noticed without a state.** The reply to an older text is the one that was right at the time of that text. Nothing in the request or the reply is different.

## 5. Compiled

- **400 owners with commands at random:** 3,539 went on, and 3,763 failed: 662 older texts, 990 texts of another query, 386 texts before there was one, 819 with too few calls and 906 with a limit that was too small. Every reply was as expected. All rows in each output, with the failures left in, are the rows of an account that knows only the bounds, in order.
- 806 commands asked for no page. 1,491 gave pages and the same number again.
- **Two texts with the same number always stood after the same rows,** for 185 places in the 400 days. This is tested and not proved.

Nine pages, bounds 20 and 20, target 60:

| Way | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: |
| Owner, one process | 1053 (1001-1067) | 2282.4 | 0.61 |
| By hand, one process | 1060 (990-1076) | 2282.6 | 0.61 |
| By hand, nine processes | 1132 (1055-1331) | 2283.5 | 0.61 |
| Never stopped | 215 (197-221) | 403.5 | 0.61 |

**The owner replays as much as a user by hand.** Each command makes the transitions from the beginning again, which is CA36J's cost of 1 + k/2 searches for k stops. An owner in one process could keep the running search instead and come near the last line. That would need its own study, since such a search can't be compared with a text any more. Raw samples in [`raw.csv`](../../agda/ca37j/raw.csv).

## 6. Limits

- **One owner, in one process, one command after the other.** If the process ends, the state is lost, unless somebody stored the last text. What happens then isn't covered. The same holds for two owners with one text.
- **"Seen" means printed.** If a reply is lost between the owner and the user, the owner has moved on. A user who names the text notices that, but the owner doesn't show the page again. CA37T has to say how to recover.
- The owner's guarantee holds for its own commands. A user who takes a text away and uses it with the landed client is back in section 4's second column.
- `Desk` reads commands as text. That part is tested, not proved.
- Agda's compiler, GHC and the Python account are trusted for sections 4 and 5 only.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37j/run.py check'`, then `measure agda/ca37j` | As in sections 4 and 5, output in [`recorded.txt`](../../agda/ca37j/recorded.txt) and [`times.txt`](../../agda/ca37j/times.txt). By hand, not in CI |
| `mypy --strict agda/ca37j/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca37j/roots.txt)`, in two parts | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84b871aaf2d4d1d959928b16f54725d6b1` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
