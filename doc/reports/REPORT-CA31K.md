# Report: step CA31K (a table of entries instead of a scan)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31K in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30K](REPORT-CA30K.md) · Trace [`doc/trace/CA31K.md`](../trace/CA31K.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31K/`](../../agda/clients/CA31K), [`agda/test/refused/CA31K/`](../../agda/test/refused/CA31K), [`agda/ca31k/`](../../agda/ca31k)

## 1. Answer

**The charge can be kept in a table, and it is always the one that CA30K computes.** For any history and any rule for who gives up places, the pool with a table tells the same, and has the same sessions with the same identities (`history-same`). The total in the table is CA30K's distinct charge after each command (`total-same`).

**With many slots it matters, and with 32 a little.** All 2,048 lookups below are about a small index with eight keys, so the cost of the slots is seen. First all sessions share one entry, and then each one goes on to its own:

| Slots | Table | CA30K's scan |
| ---: | ---: | ---: |
| 32 | 17 ms | 26 ms |
| 256 | 29 ms | 503 ms |
| 1,024 | 79 ms | 7,611 ms |

With one slot there is no difference. The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A row has an identity, how many **other** sessions refer to it, and its places. So a row without any reference can't be written down. Beside the rows stands their total.

| Command | What happens to the table |
| --- | --- |
| Open | Nothing |
| Fork | One reference more |
| Look up, nothing new needed | Only the total is read |
| Look up, new places needed | One look says whether somebody else has the entry. If the places fit, the old row loses a reference, and a new row comes in front. If not, the table stays as it was |
| Release | One reference less. The row goes with the last one, and gives back its places |
| Clear | One reference less, and a new row if the smaller entry fits |
| A rule gives up entries | Their rows go, whatever their references |

Each operation passes over the rows once at most, and there are never more rows than slots (`rows-within`). The scan compares all pairs of sessions, up to three times for each lookup.

**The commands are CA30K's own.** Only the decisions read the table. That is why the proof needs nothing about replies.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, any rule and any history:

| Statement | Name |
| --- | --- |
| **What is told, the sessions, their entries and identities are CA30K's after each command** | `history-same`, `told-same` |
| **The total is CA30K's charge** | `total-same`, `total-is-charge` |
| So it is within the budget | `total-within` |
| For each identity, the table has the number of sessions that refer to it, and its places. No identity has two rows | `tables-right`, `Right` |
| There are at most as many rows as slots | `rows-within` |
| **An identity that was given and has no row gets none again** | `stale-has-no-row` |

By `history-same`, CA30K's theorems on replies, bounds and identities hold for this pool without a further proof.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Three forks of a session with three places | One row. The references go up, the total stays | `hot` |
| One of two sessions goes on | A new row with five places. The old row stays with one reference | `goes-on` |
| **A growth that fails** | The table is the one before it | `failed-growth` |
| **A part is cleared while shared** | The old row stays, and the smaller entry is a new row if it fits | `clear-shared` |
| **The last reference** | The row goes with it, and not before | `last-reference` |
| A shared entry is given up | Its row goes at once | `given-up` |
| **A stale identity** | No row is found. One reference more or less changes nothing | `stale` |
| No slot, no budget, names that nobody has | The table stays | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| A fork isn't counted | `fork-uncounted`, `ForkUncounted`: the first release gives back places that the other session still has |
| Each release gives the places back | `given-back-early`, `GivenBackEarly` |
| After a growth that fails, the reference isn't put back | `growth-forgets` |
| A row is expected after the last release | `StaleRow` |

**Tested by hand, not in CI.** Eight faults were put into copies of `Table`, and Agda refused the proofs each time: the three wrong ways above, a last release that keeps the row, a clear without room that still makes a row, a new row that isn't added to the total, given-up rows that stay in the total, and a single reference that is taken for a shared one.

## 5. Compiled

**8,540 histories with 204,960 commands agree, with both rules,** with an account in Python that keeps a set of places for each entry. Compared are everything that is told, and after each command the total and each row with its identity, references and places. CA30K's pool tells the same, and has the same charge. The histories have 2,725 growths that fail, 1,152 parts cleared while shared, and 4,878 last releases. A table in which forks aren't counted is noticed in 1,930 of them.

**Lookups and updates, each for itself.** Counted is how often a row, or the end of the rows, is met. For the scan it is how often a session is met in the search for an identity. One entry for all at first, then one each, and 2,048 lookups:

| Slots | Rows met by lookups | Rows met by updates | Sessions met by the scan |
| ---: | ---: | ---: | ---: |
| 32 | 378 | 409 | 974,988 |
| 256 | 23,005 | 23,260 | 58,371,198 |
| 1,024 | 365,085 | 366,108 | 997,554,140 |

If all sessions keep one entry, the table's lookups meet no row at all, since only the total is read. The scan still passes over all sessions, at 1,024 slots 2,097,152 of them.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In the last two columns the charge is told before each reply, so that both ways must have it after each command:

| Slots | History | Table | Scan | Table, charge told | Scan, charge told |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | One entry | 15 | 17 | 16 | 14 |
| 32 | One entry for all | 15 | 17 | 16 | 19 |
| | Then one each | 17 | 26 | 24 | 36 |
| | Then one each, room for about half, the oldest go | 44 | 59 | 46 | 69 |
| 256 | One entry for all | 26 | 36 | 26 | 49 |
| | Then one each | 29 | 503 | 39 | 914 |
| | Then one each, room for about half, the oldest go | 171 | 869 | 166 | 1,246 |
| 1,024 | One entry for all | 64 | 109 | 67 | 173 |
| | Then one each | 79 | 7,611 | 83 | 13,125 |
| | Then one each, and all are released | 100 | 8,035 | 98 | 14,374 |
| | 2,048 times a fork and its release | 57 | 45 | 50 | 156 |

**What the table doesn't help:** forks and releases alone, since CA30K computes no charge for them, and the list of entries that a rule is told, which both make by a search for each entry. At 256 slots with too little room, that list is most of the 171 ms.

**Memory, repaired on 28 December after the first landing.** At first the table was brought up to date only when somebody read it. If only replies were wanted, releases left unevaluated work that held on to old lists of sessions. CA31S found this. Now `settled` brings the table up to date with each command. It distinguishes a total of zero from others and says the same in both cases (`settled-is`), so replies and all statements of section 3 are as before. Largest live data in MB, one entry, then one each, and all are released at the end:

| Slots | Before | Now | Scan |
| ---: | ---: | ---: | ---: |
| 32 | 0.57 | 0.57 | 0.57 |
| 256 | 1.25 | 0.71 | 0.71 |
| 1,024 | 13.48 | 1.41 | 1.36 |

The price is that updates are made also if nobody reads the table, as the counts in `recorded.txt` show. No history got slower beyond its range.

Starting and stopping alone take 0.78 ms. No run was stopped or skipped. The largest live data of all runs are 1.42 MB. Ranges, allocation and live data are in [`times.txt`](../../agda/ca31k/times.txt), the counts in [`recorded.txt`](../../agda/ca31k/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca31k/raw.csv).

## 6. Limits

- One pass at most over the rows for each operation is read off the definitions. That there are at most as many rows as slots is proved. The counts and times are measured.
- The search for a session's name still passes over the sessions, as in CA30K.
- A rule is still told a list of all entries, and to make it costs more than one pass.
- The table is private to the pool. A caller who builds a table by hand gets no theorem. `Right` says what is asked of one.
- Old pools that a caller keeps have old tables, and aren't charged. That is as in CA30K.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31k/run.py record'`, then `measure 7 agda/ca31k/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca31k/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca31k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Use the table if a pool may have more than a few dozen slots.** Below that it saves little, though it costs nothing that is seen.
2. **Keep CA30K's charge as the definition.** It is short and says what is meant. The table is a fast way to the same number.
3. **If rules that give up entries matter with many slots, change what a rule is told.** The table has all identities and places, but not the order of last use.

No decision of Tim's is needed for this step to land.
