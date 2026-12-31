# Report: step CA36J (any number of stops through the shared driver)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36J in `doc/TASK-AGDA-CA36.md` (PR 1571) · Follows [CA35I](REPORT-CA35I.md) · Trace [`doc/trace/CA36J.md`](../trace/CA36J.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36J/`](../../agda/clients/CA36J), [`agda/test/refused/CA36J/`](../../agda/test/refused/CA36J), [`agda/ca36j/`](../../agda/ca36j)

## 1. Answer

**A saved search can be stopped and reopened any number of times. All rows together, in order, and the last status are those of one search that never stopped.** CA35I proved it for one stop. The theorem holds for any queries of `Saved`, and nothing in `Saved` was changed.

`Kept` describes what a user has after the first process and any number of reopenings: the pages asked for, all lines, and the last text. For everything that a user can have in this way:

| Proved | Name |
| --- | --- |
| The rows of all lines, in order, and the last status are those of one search that never stopped | `as-one` |
| The last text is the one that belongs to the last number shown. It has no trace of the stops | `its-text`, `never-stopped` |
| The same pages, stopped in two ways, leave the same rows, status and text. So one more page, or anything else, gets the same reply after both | `however-stopped`, `next-alike` |
| With enough calls a reopening always works and gives a text | `goes-on-so` |
| With too few calls the lines have no rows, no status and no number, and there is no text | `too-few` |
| A refused text gives its reason, no line and no text | `not-taken` |
| At `exhausted`, each row is there as often as in any complete search. For `bundle`, as often as the source program derives it | `nothing-lost`, `Right.each-once` |

Stores, page sizes, quotas, limits on the text and the division of the calls are free at each stop.

## 2. What a user has to do

1. **Always go on from the last text.** An older text is still valid, and then rows come twice. No process can notice it. `Kept` excludes it, and `OlderText` is the refused example.
2. **Allow at least the last number shown so far,** and not only what the last process added. A number counts from the start of the search. `OwnNumber` is the refused example.
3. **After a process that failed, keep the old text.** Nothing was lost.

If a process showed no page, the number to use is the last one that was shown before it.

## 3. An example

Bounds 1 and 1, target 4. The rows are `0,1` and `2,0`.

| Process | Asked | Lines | Number in the text |
| --- | --- | --- | ---: |
| 1 | A page with a quota of 10 | `\| 10 cut` | 10 |
| 2 | No page | `there` | 10 |
| 3 | A page of one row | `there`, `0,1 \| 20 cut` | 20 |
| 4 | An empty page | `there`, `\| 20 cut` | 20 |
| | 19 calls in place of 20 | `missing 1`, `missing 1`, `no text` | |
| | A text without its last point | `malformed` | |
| 5 | The rest, with the calls in two parts | `missing 7`, `there`, `2,0 \| 40 exhausted` | 40 |
| 6 | One more page | `there`, `\| 40 exhausted` | 40 |

`Controls` computes each line in Agda. `Controls.history` is the same history as a `Kept`, with every premise computed.

## 4. Compiled

Each part ran in a process of its own, with CA35I's landed client.

- **200 searches with up to 29 stops:** 2,206 reopenings. 628 followed a page that was cut without a row, 383 asked for no page, and 1,367 showed pages without a new transition.
- **733 processes in between had to fail:** 215 had one call too few, 246 a malformed text and 272 another query. Each did, and the old text went on to work.
- **The reference** is a search that never stopped, and also an account in Python. The account writes every text itself. It also predicts the rows and their order from the bounds alone, for three first limits.
- **Stopped after every single transition:** 41 and 139 processes for two queries, with the same rows and the same last text.

Bounds 20 and 20, target 60, 70 rows. The search is stopped in equal parts:

| Stops | Transitions of all processes | All processes, ms: median (range) | Allocated, MB | Largest live data in one, MB |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 122062 | 151 (149-154) | 403 | 0.61 |
| 1 | 183093 | 229 (227-231) | 648 | 0.61 |
| 2 | 244126 | 309 (308-313) | 884 | 0.61 |
| 4 | 366192 | 477 (461-500) | 1352 | 0.61 |
| 8 | 610330 | 788 (781-805) | 2283 | 0.61 |
| 16 | 1098678 | 1420 (1400-1473) | 4137 | 0.61 |
| 32 | 2075134 | 2703 (2656-2825) | 7845 | 0.61 |

**Every stop in equal parts adds half a search.** With k stops the work is 1 + k/2 times the search, because each process makes all earlier transitions again. That is arithmetic about the plan, and the counts and times follow it. No process keeps more than 0.61 MB. The times include starting the processes, about 3 to 5 ms each. Raw samples in [`raw.csv`](../../agda/ca36j/raw.csv).

## 5. Limits

- All processes are of one program, and the theorem says nothing about rows that another program writes in another way. That is CA36I and CA36T.
- `Kept` describes what a user does. No program checks that a user goes on from the last text.
- The number of transitions made again is measured and counted, not a theorem here.
- Agda's compiler, GHC and the Python account are trusted for section 4 only.

## 6. Recommendation

No change. The three rules of section 2 belong in the guide when it next changes, above all the first one, which nothing checks. A client that stops very often should ask for larger pages.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one number changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36j/run.py check'`, then `measure agda/ca36j` | As in section 4, output in [`recorded.txt`](../../agda/ca36j/recorded.txt) and [`times.txt`](../../agda/ca36j/times.txt). By hand, not in CI |
| `mypy --strict agda/ca36j/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca36j/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d878051e87f7514eb0b44309bd2989dde4260` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
