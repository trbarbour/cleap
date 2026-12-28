# Report: step CA31S (common indexes with a table of entries)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31S in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA31K](REPORT-CA31K.md) and [CA31L](REPORT-CA31L.md) · Trace [`doc/trace/CA31S.md`](../trace/CA31S.md) · Base `8d47528e70de94abe6a48fcec8694ee81fcbc470` · Sources [`agda/clients/CA31S/`](../../agda/clients/CA31S), [`agda/test/refused/CA31S/`](../../agda/test/refused/CA31S), [`agda/ca31s/`](../../agda/ca31s)

## 1. Answer

**The two fit together.** CA31L's families, where all forks of a request have one common index, can keep their charge in CA31K's table. For any history the pool with the table tells the same as CA31L's, and has the same sessions, families and identities (`history-same`). Its total is CA31L's charge after each command (`total-same`).

**It matters with many entries, and not with one family.** 2,048 lookups about a small index with eight keys, then all sessions are released:

| 1,024 sessions | Table | CA31L's scan |
| --- | ---: | ---: |
| Each opened for itself | 168 ms | 3,430 ms |
| Hot forks that each clear all for themselves | 213 ms | 9,339 ms |
| Families of 32 | 88 ms | 141 ms |
| One family, cold forks | 91 ms | 84 ms |
| One family, hot forks | 86 ms | 95 ms |

In one family every lookup that needs places serves all members, so CA31L has nobody else's entries to add up. The last two rows don't differ beyond their ranges.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A row has an identity, how many **other** sessions refer to it, and its places. Beside the rows stands their total. This is CA31K's table, unchanged.

| Command | What happens to the table |
| --- | --- |
| Open | Nothing |
| Fork | One reference more |
| Look up, nothing new needed | Nothing |
| **Look up, new places needed** | The row of the extended entry is set aside with all its references. If the longer index fits beside the total that is left, it gets one new row, with a reference for each member that it serves. If not, the table is the one before |
| Release | One reference less. The row goes with the last one, and gives back its places |
| Clear | One reference less, and a new row if the smaller entry fits |

**Why the whole row may go:** CA31L gives the longer index to every member of the family that has the extended entry, and an entry belongs to one family only. So nobody can still refer to it.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history:

| Statement | Name |
| --- | --- |
| **What is told, the sessions, their families, entries and identities are CA31L's after each command** | `history-same`, `told-same` |
| **The total is CA31L's charge** | `total-same` |
| So it is within the budget | `total-within` |
| For each identity the table has the number of sessions that refer to it, and its places. No identity has two rows | `tables-right` |
| There are at most as many rows as slots | `rows-within` |
| Without the row of the extended entry, the table is right for the sessions that the longer index doesn't serve | `extended-right` |
| With the new row it is right for all | `for-all-right` |
| **An identity that was given and has no row gets none again,** whether it went by a release, a clear or a longer index | `stale-has-no-row`, `told-gone` |

By `history-same`, CA31L's theorems on replies, bounds and families hold for this pool without a further proof.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **Four cold forks** | The first number makes one row for all four. A longer index takes its place, again for all | `cold` |
| **Hot forks, and one goes on** | The older row goes with both references, and the new row has both | `hot` |
| A growth that fails | The table is the one before it | `failed-growth` |
| A member clears for itself and grows again | Its rows are its own, and the others' row stays | `apart-by-clear` |
| **Release at the last reference,** after cold forks, after hot forks, and after a longer index took over | The row goes with the last one and not before, whoever asked first | `last-reference` |
| **A stale identity,** cold, hot, or replaced by a longer index | No row is found, and no operation makes one | `stale` |
| No slot, no budget, names that nobody has | The table stays | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| Only the session that asked is counted in the new row | `siblings`, `SiblingUncounted`: its release gives back five places that a sibling still has |
| The older row loses one reference only | `charged-to-nobody`, `OldRowStays`: three places are charged that nobody has, also after both releases |
| After a growth that fails, the older row isn't put back | `not-put-back` |
| A row is expected for an identity that a longer index replaced | `StaleRow` |

**Tested by hand, not in CI.** Eight faults were put into copies of `Counted`, and Agda refused the proofs each time: the three wrong ways above, members that aren't served are counted, a new row that isn't in the total, a decision that reads the total with the older row, a fork that isn't counted, and a clear that keeps the old reference.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that keeps a set of places for each entry. Compared are everything that is told, after each command the total and each row with its identity, references and places, and CA31L's charge, families and entries on the same histories. In them 7,223 longer indexes are kept, and 1,786 identities go stale by one. 2,012 releases are of the last reference and 1,993 of another one. 974 parts are cleared of an entry that others keep. A table in which siblings aren't counted is noticed in 1,376 histories.

**The work.** Counted is how often a row is met by an update, how often a member is met when those that are served are counted, and for the scan how often a session is met in the search for an identity:

| Slots | History | Table: rows | Table: members | Scan: sessions |
| ---: | --- | ---: | ---: | ---: |
| 256 | Each opened for itself | 32,896 | 65,536 | 5,559,680 |
| | Hot forks that each clear | 131,839 | 65,537 | 13,948,160 |
| 1,024 | Each opened for itself | 524,800 | 1,048,576 | 357,389,824 |
| | Hot forks that each clear | 2,100,223 | 1,048,577 | 894,260,224 |
| | Families of 32 | 19,696 | 196,608 | 1,999,872 |
| | One family, cold forks | 1,034 | 6,144 | 0 |

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In the last two columns the charge is told before each reply, so that both ways must have it after each command:

| Slots | History | Table | Scan | Table, charge told | Scan, charge told |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | Opened | 18 | 15 | 17 | 18 |
| 32 | Each opened for itself | 22 | 22 | 22 | 38 |
| | One family, cold | 21 | 19 | 20 | 25 |
| | One family, hot | 16 | 21 | 20 | 21 |
| | Hot forks that each clear | 20 | 24 | 19 | 32 |
| 256 | Each opened for itself | 46 | 113 | 55 | 796 |
| | One family, cold | 34 | 35 | 37 | 61 |
| | One family, hot | 31 | 28 | 35 | 67 |
| | Hot forks that each clear | 42 | 190 | 51 | 1,056 |
| | Families of 32 | 29 | 33 | 33 | 89 |
| 1,024 | Each opened for itself | 168 | 3,430 | 173 | 14,391 |
| | One family, cold | 91 | 84 | 98 | 193 |
| | One family, hot | 86 | 95 | 99 | 208 |
| | Hot forks that each clear | 213 | 9,339 | 232 | 27,480 |
| | Families of 32 | 88 | 141 | 125 | 539 |
| | 2,048 times a fork and its release | 47 | 56 | 63 | 241 |

With 1 and 32 slots the ranges overlap if only replies are told.

**Memory: a fault was found and repaired.** In the first version the table was brought up to date only when somebody read it. The unevaluated work held on to old lists of sessions: up to 70 MB of live data with 1,024 slots, against 7 MB for the scan. Now each command brings the table up to date. In all histories measured the live data are within 0.03 MB of the scan's, 6.8 MB at most.

**CA31K has the same fault, smaller.** Its table is also put off if only replies are wanted. In one more run, 1,024 sessions with one entry are released at the end of CA31K's history. Then its table has 12.8 MB of live data and the scan has 0.9 MB. If the charge is read now and then, the work isn't put off. The same repair would do.

Starting and stopping alone take 0.89 ms. No run was stopped or skipped. Ranges, allocation and live data are in [`times.txt`](../../agda/ca31s/times.txt), the counts in [`recorded.txt`](../../agda/ca31s/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca31s/raw.csv).

## 6. Limits

- A longer index still costs one pass over all sessions to count those that it serves, and one to hand it out. CA31L makes the second one too.
- The search for a session's name passes over the sessions, as before.
- One pass at most over the rows for each update is read off the definitions. That there are at most as many rows as slots is proved. Counts, times and memory are measured.
- That the table is brought up to date with each command is how the compiler treats a distinction of cases. It is measured, not proved.
- Independent sessions share nothing, a member that cleared stays apart, and nobody gives up places for another family. That is as in CA31L.
- A caller who builds a table by hand gets no theorem. `Right` says what is asked of one.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31s/run.py record'`, then `measure 7 agda/ca31s/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca31s/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca31s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 8d47528e70de94abe6a48fcec8694ee81fcbc470` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Use this pool if there may be many families, or if members clear parts for themselves.** It tells what CA31L tells, and was never clearly slower.
2. **For a single family, CA31L alone is enough.** Its charge is cheap there.
3. **Keep CA31L's charge as the definition.** The table is a fast way to the same number.
4. **Repair CA31K's table in the same way if it is used by itself.** That is two small changes, with proofs by `refl`.

No decision of Tim's is needed for this step to land.
