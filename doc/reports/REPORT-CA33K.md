# Report: step CA33K (a map from each family to its members)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33K in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32S](REPORT-CA32S.md) · Trace [`doc/trace/CA33K.md`](../trace/CA33K.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33K/`](../../agda/clients/CA33K), [`agda/test/refused/CA33K/`](../../agda/test/refused/CA33K), [`agda/ca33k/`](../../agda/ca33k)

## 1. Answer

**An index is now handed out within its family, without meeting any other one, and nothing that is told changes.** Each family has a map of its members' names. It has the same shape as the map of sessions, so one walk goes along both at once. It needs no search for a name, and stops where the family has nobody.

| Proved for any history | Name |
| --- | --- |
| The same is told as by CA32S's passes over all sessions | `told-same` |
| The sessions, names and identities are the very same, and so is the charge | `pool-same`, `charge-same` |
| Whoever is in a family's map is there and in that family, and nobody is missing | `always-fits` |
| The walk has at most d + 1 nodes for each member, if names have at most d digits | `walk-short` |
| A family without members has no map | `no-empty-group` |

**With many families it is up to twelve times as fast. With one large family it is a little slower.** Times in ms for 4,096 sessions, replies only:

| History | By families | By passes (CA32S) |
| --- | ---: | ---: |
| 4,096 families, one grows and gives back 1,024 times | 40 | 508 |
| 4,096 families, each gets its index and goes | 298 | 1,300 |
| 128 families of 32, one index each, then 2,048 lookups | 64 | 76 |
| **One family, a member clears for itself and asks again 1,024 times** | **359** | **332** |
| **One family, 2,048 times a fork and its release** | **48** | **37** |

With 2 or 32 sessions the map of families costs about 2 ms on 20 for 1,024 rounds of growing or 2,048 forks and releases, and gains nothing.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

| Command | What happens to the families |
| --- | --- |
| Open | A new family, with the session's own name |
| Fork | The new name joins the family of the session that it comes from, also if that one was a fork |
| Release | The name leaves. With the last one the family goes too |
| An index is handed out, by a lookup or a clear by several | A walk along the family gives it to those that it serves, and a second one counts them |
| A clear by one member for itself, a lookup that keeps no new index | Nothing |

**Who is served hasn't changed.** A member with an index of its own is met by the walk and passed over, as in CA31L.

**The rows are in a map too,** under their identities. In CA32S they are a list, and to replace a row passes over the rows of other families. So without this, a longer index would still look at strangers: 8,390,656 rows in the second history above.

**Two leaks of the first version.** A compiled program puts off what isn't needed yet. In the first version each walk left a call that does nothing at every place where the family has nobody. After 1,024 rounds in a family of 4,096 that held 168 MB. Now such a side is handed on as it is (`along-left`, `along-right`), and it is 1.7 MB. And if nobody needs an index, forks and releases were put off for ever. `with-groups` brings the families up to date after each act. In both cases the new cases say the same as before, which is proved (`along-node`, `onward-is`).

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history with both kinds of clear:

| Statement | Name |
| --- | --- |
| A walk along a group is a pass over all sessions, if the change leaves everybody outside alone | `along-each`, `total-along-is` |
| A family's map has as many names as there are sessions of this family | `group-counts` |
| Opening, forking, releasing, a changed index and a handed-out index keep the families right | `join-fits`, `leave-fits`, `changed-fits`, `each-fits` |
| Each operation on the map of rows says what CA31S's says on the list | `taken-off-alike`, `one-less-alike`, `one-more-alike`, `new-entry-alike` |
| One act tells the same as CA32S's, and leaves an equal pool | `step-follows` |
| **Any history tells the same, with equal pools and the same charge** | `told-same`, `pool-same`, `charge-same` |
| The charge is within the budget, and the words are CA31L's at any two budgets | `charge-within`, `as-in-CA31L` |
| **The walk is short, whoever else is there** | `walk-short` |

`pool-same` is an equation between pools, not only a relation. So all that CA32S and CA32L prove about sessions holds here as it is.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Two families, with a fork of a fork | Each has its members, and the forked session has no family of its own | `joined-as-born` |
| An index for each of them | It goes to its family only, and its row counts these | `one-family-served` |
| **The session that a family began with goes first** | The family stays under its name, and new forks still join it | `beginner-goes` |
| Names that have gone, or that nobody has | No family changes | `stale-names` |
| **The last release,** with a clear after each one | The charge of CA32S, and in the end no family and no row | `last-one` |
| Names given twice, the asker's own, and those of another family | They count for nothing | `named-again` |
| Conflicting versions in one family | They stay in one family, and an index goes only to its own | `conflict` |
| No slot, no budget | As in CA32S | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| A release leaves the name in the family | `names-left`, `NameLeft`: twenty nodes, and nobody is there |
| A fork joins a family under the name of the session that it comes from | `missed`, `ForkMissed`: the index misses it |
| The new row counts the whole family | `group-counted`, `GroupCounted`: a place stays charged after everybody has gone |

**Tested by hand, not in CI.** Eleven faults were put into copies of `Families`, and Agda refused the proofs each time: a fork with a family of its own, an opened session without one, a name that stays after the release, an empty family that is kept, a new member that replaces the others, a walk without the right side, one that counts strangers, a row that counts the asker, an old row whose places stay, a fork without a reference, and a new row in the place of another one.

## 5. Compiled

**8,540 histories with 204,960 acts agree** with an account in Python that keeps a set of places for each entry. Compared are what is told, by both ways, the charge and every row, the sessions, the size of the map, and the members of each family. 50,224 acts leave several families, 995 indexes go to several members while another family is there, 6,104 families end, and 2,006 releases take the first session of a family that goes on. If a fork joins the wrong family, the sessions differ in 654 histories.

**The work of 4,096 sessions, replies only.** Names: nodes met by searches and by changes under one name. Handing out: nodes met when an index is handed out and its members are counted. Rows: rows of a list that are met:

| History | Way | Names | Handing out | Rows |
| --- | --- | ---: | ---: | ---: |
| 4,096 families, one grows and gives back | Families | 83,963 | **8,191** | 0 |
| | Passes | 47,118 | 33,550,335 | 4,094 |
| 4,096 families, each gets its index and goes | Families | 675,892 | **139,306** | 0 |
| | Passes | 180,201 | 67,117,031 | 8,390,656 |
| 128 families of 32, then lookups | Families | 247,534 | 83,719 | 0 |
| | Passes | 111,143 | 2,091,150 | 0 |
| One family, a member clears for itself and asks again | Families | 176,172 | 12,579,844 | 0 |
| | Passes | 52,238 | 16,771,077 | 8,191 |
| One family, a fork and its release | Families | 276,479 | 4 | 0 |
| | Passes | 124,929 | 6 | 8,190 |

For one grower the walk has the same length with 2 sessions as with 4,096.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In brackets the charge is told before each reply:

| Sessions | History | By families | By passes (CA32S) |
| ---: | --- | ---: | ---: |
| 2 | One grows and gives back | 23 (23) | 21 (21) |
| | One family, a member clears for itself and asks again | 22 (22) | 20 (20) |
| | One family, a fork and its release | 16 (17) | 14 (15) |
| 32 | One grows and gives back | 22 (23) | 23 (24) |
| | One family, a member clears for itself and asks again | 24 (25) | 23 (22) |
| | One family, a fork and its release | 16 (17) | 14 (15) |
| 256 | One grows and gives back | 23 (24) | 47 (48) |
| | Each gets its index and goes | 15 (15) | 17 (18) |
| | One family, a member clears for itself and asks again | 41 (42) | 38 (38) |
| | One family, a fork and its release | 17 (19) | 15 (17) |
| | Families of 32, then lookups | 15 (15) | 14 (15) |
| 4,096 | One grows and gives back | 40 (43) | 508 (513) |
| | Each gets its index and goes | 298 (327) | 1,300 (1,324) |
| | One family, a member clears for itself and asks again | 359 (364) | 332 (336) |
| | One family, a fork and its release | 48 (51) | 37 (40) |
| | Families of 32, then lookups | 64 (67) | 76 (80) |

**Live data:** the families take at most 3 MB more with 4,096 sessions, and nothing that grows with the length of the history: up to 32 sessions the two ways agree to 0.03 MB. The histories with a fork and its release were also run four times as long, and there the two ways hold the same.

Starting and stopping alone take 0.6 ms. No run was stopped or skipped. Ranges, allocation and live data are in [`times.txt`](../../agda/ca33k/times.txt), the counts in [`recorded.txt`](../../agda/ca33k/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca33k/raw.csv).

## 6. Limits

- **One large family gains nothing.** Everybody may have to be served, so the walk is as long as the pass, and the families have to be kept up to date besides.
- The walk also meets members that keep an index of their own.
- `walk-short` is a formal bound on the size of a family's map. That a walk enters no more than this map is seen in the definition and in the counts, not stated as a theorem. Times and memory are measured.
- The two leaks were found by measuring. No theorem speaks about what a compiled program holds.
- The limits of CA32S on clears stay: a clear in vain isn't remembered.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33k/run.py record'`, then `measure 7 agda/ca33k/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca33k/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca33k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Use it for a pool with hundreds of sessions in many families.** That is the case that CA32S didn't help.
2. **Keep CA32S for one large family,** and CA32L's list for small pools.
3. After this, no command passes over sessions of another family. What is left in proportion to a family is work for its own members.

No decision of Tim's is needed for this step to land.
