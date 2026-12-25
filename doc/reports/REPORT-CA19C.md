# Report: step CA19C (narrowable answers from the runtime's search)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA19.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA19.md), CA19C · Trace [`doc/trace/CA19C.md`](../trace/CA19C.md) · Base `c353322` · Sources [`agda/clients/CA19C/`](../../agda/clients/CA19C), [`agda/test/refused/CA19C/`](../../agda/test/refused/CA19C)

## 1. Answer

**Yes. CA18C's narrowable answers can be made from the list that `Kics.Runtime.search` returns, but not from that list alone.** Each position in it needs its region, the bits that its path has read. With the regions, narrowing first and reading out once gives the same list as writing out all rows and then filtering, and it is the list that CA18C delivers (`with-regions`).

**The runtime can supply the regions itself, without any change.** A program can return with each value what it has read. The runtime's search of this noted program gives the same values, order and status as before, and the region is beside each value (`noted`, `runtime-noted`, `from-runtime`).

**A search that was cut can go on, if each stopped path is replaced where it stands.** That is the runtime's list for all the fuel at once (`in-place`). If the later answers are put behind the earlier ones, the bag is the same (`same-bag`), but the order in general isn't (`put-behind`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Noted` | Successes with their regions, the noted program, the two ways to read out. No proof |
| `Linked` | The link to the runtime's search, and the main theorem |
| `Positions` | What one position of the runtime's list stands for |
| `Resumed` | More fuel, in place and behind |
| `Controls` | Closed runs of the runtime's search, and wrong ways |

The programs are CA15B's: `n` bits that all alternatives share, each with a key of its own. The runtime searches `tree n key t`, the program as a tree of the runtime. The visible bits and the conditions are CA18C's.

## 3. What is proved

For every program of the fragment, all distinct keys, every fuel and every list of conditions:

| Statement | Name |
| --- | --- |
| The runtime's answers are the values of CA15B's successes, position by position | `runtime-values`, `attached` |
| **The search of the noted program returns exactly the successes, each with its region, and the status.** Without the notes it is the original outcome | `runtime-noted`, `same-answers`, `same-status` |
| **Narrow, then read out, equals expand, then filter**, for the runtime's list with regions, in order and with repetitions. Both are CA18C's `delivered` | `with-regions`, `from-runtime`, `as-specified` |
| Two filters in a row are one with both conditions | `then-more` |
| For each row of a position's region the program returns the value at that position | `arises` |
| **No row belongs to two positions**, also if their values are equal | `one-position` |
| With one unit of fuel for each bit, each row with a value belongs to a position | `has-position` |
| Narrow now, go on later in place: the runtime's successes for all the fuel, narrowed | `in-place` |
| Path by path, the list for more fuel has what the path had or what it finds later | `path-by-path` |
| Put behind, the successes are the same bag, with their regions | `same-bag` |

`runtime-noted` also holds for a search that begins with decisions, if the note begins with the same ones (`Agree`). The main theorem is stated from the start of the search, where CA18C states its own.

## 4. The evidence that a bare list lacks

The evidence is one partial assignment for each position. There are two sources for it: the account of CA15B, which needs the program and the fuel again, or the noted program.

**It can't be rebuilt from the outcome** (`no-rebuilding`). One program returns `true` if x is false and fails otherwise. The other returns `true` if x is true and fails otherwise. The outcomes are equal, one answer and `exhausted`. The rows behind them are different. So no function from outcomes to rows is right for both. It would have to be told the program as well. This pair is the smallest that I know of: one bit is read, and there is one answer.

## 5. Controls

| Case | Name |
| --- | --- |
| Cut on the left, an answer on the right, then all the fuel | `left-is-cut`, `all-the-fuel`, `in-its-place` |
| Two equal values, with regions of four rows and two | `twins-found`, `twins-rows` |
| One region that a condition refuses as a whole, beside one that keeps two rows | `refused-region` |
| Two filters in a row | `two-filters` |
| No fuel; a search that begins with a decision | `no-fuel`, `begun-right` |

| Wrong way | What goes wrong |
| --- | --- |
| **Later answers behind the earlier ones** | The answer from the right comes before those from the left (`put-behind`, `PutBehind` refused) |
| One region for all equal values | Eight rows and not six. Those of the second answer are missing, and those of the first are there twice (`one-for-all`, `OneForAll` refused) |
| A note that forgets the decisions the search began with | Eight rows and not four (`unread-start`, `ForgottenStart` refused) |
| Rows from the outcome alone | `no-rebuilding`, `OutcomeAlone` refused |
| A list with an answer taken for a complete one | The status is still `cut` (`CutAsComplete` refused) |

Five refused files, each with an accepted twin.

## 6. Limits

- **CA15B's fragment.** The tree must be the image of such a program. For a generated program one would have to prove that first. The note is made on the program, and a generated one would need it from the generator.
- **Distinct keys.** With one key for two bits, the search's decisions no longer say the same as the partial assignment. CA19A studies repeated keys.
- **One context** of bits for all alternatives, as in CA18C. Private unknowns are CA19D.
- The noted list has only successes. Failures, stopped paths and what they still owe are in CA18C's account, and the runtime reports only that something was cut. So the runtime's outcome is enough for narrowing, and not for going on.
- `same-bag` is about successes before any condition.
- The cost of the notes isn't studied.

**For the shared code:** nothing is proposed. If a client wants to narrow answers of the runtime's search, `noted` is the smallest addition: it changes the program and leaves the search as it is.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh` | Passed, all eight parts, in 38 minutes. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca19c/roots.txt)` | Passed. The five modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases, and `no-rebuilding`. **Tested:** the closed cases of section 5, by reduction inside Agda. **Measured:** nothing.
