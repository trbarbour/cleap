# Report: step CA32L (a clear only if it gives places back)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32L in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31L](REPORT-CA31L.md) · Trace [`doc/trace/CA32L.md`](../trace/CA32L.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32L/`](../../agda/clients/CA32L), [`agda/test/refused/CA32L/`](../../agda/test/refused/CA32L), [`agda/ca32l/`](../../agda/ca32l)

## 1. Answer

**A clear can be limited to those that give places back, and nobody is told anything else.** A clear names the sessions that give up a part of their common index. It happens only if no other session keeps that index, and only if the smaller one has fewer places. Then all of them have the smaller index together. Otherwise nothing changes.

| Proved for any history | Name |
| --- | --- |
| Each such clear leaves the charge as it is, or makes it less | `gives-back` |
| The entries stay within the budget | `within` |
| What is told is what CA31L tells, at any two budgets | `as-in-CA31L`, `thrifty-same` |
| **A family always has one index, also with clears** | `united` |

In CA31L the last one holds only without clears.

**It saves much when a whole family asks, and it can hurt.** 256 sessions of one family with one index of 64 places, replies only:

| History | Each clears for itself (CA31L) | Clears made thrifty | One clear that names all |
| --- | ---: | ---: | ---: |
| All ask for a clear, then 2,048 lookups | 386 ms, 16,384 places | 62 ms, 64 places | 59 ms, 64 places |
| 2,048 clears while a sibling keeps the index | 707 ms | 29 ms | |
| **One asks, then all siblings go, and another family needs the room** | **52 ms** | **1,331 ms** | 51 ms |

In the last history the clear came too early. It did nothing, it isn't remembered, and the index stays when the last sibling goes. The other family finds no room and works out each number anew. A clear after the releases takes 51 ms.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`together n ns bs`: session n and the sessions ns give up the part `bs` of n's index.

| Question | If no | If yes |
| --- | --- | --- |
| Does n have an index? | Nothing changes | Go on |
| Is each session that has this index n or one of ns? | Nothing changes | Go on |
| Has the index without that part fewer places? | Nothing changes | The smaller index is a new entry, for all of them |

**The keepers are counted.** One pass over the sessions counts those that have this entry and aren't named. Entries are compared by identity, so no index is looked into. The smaller index is made only if the count is zero.

**No room is needed.** CA31L's clear makes a copy for one member, which must fit beside the index that the others keep. Here the smaller index takes the place of the larger one, so it always fits.

**Every other command is CA31L's own,** also its clear for one member, which can still be asked for. `thrifty` turns each clear of a CA31L history into one that names nobody else.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history in which both kinds of clear may stand:

| Statement | Name |
| --- | --- |
| The state is as sound as CA31L asks for: charges are honest, one entry has one content, families have one request, limits are kept | `act-sound`, `acts-sound` |
| **At most the budget is charged, and there are at most as many sessions as slots** | `within` |
| **The same words as in CA31L,** at any two budgets, whoever is named beside | `as-in-CA31L` |
| **After a clear by several the charge is the same or less** | `gives-back` |
| If nobody keeps an index, each session that had it was named | `only-those-named` |
| The charge of a family's index is its places, and what the others have besides | `shared-charge` |
| **If no member clears for itself, all members of a family have the same index after each act** | `united` |

**The permitted changes of the policy** are the budget, who is named beside, and whether a clear is thrifty or CA31L's. All of them leave the words alone, since a reply never depends on what is stored.

`united` has a consequence for callers: starting from an empty pool, with thrifty clears only, a clear happens only if all members that are left are named. A proper part of a family can't free anything.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **One or two of three sessions are named** | Nothing changes | `proper-subset` |
| All three are named, in another order, one twice | All places are given back, and they still have one index | `whole-family` |
| Only one side of the index goes | One place is left for all | `part-of-it` |
| **The last reference** | The same clear does nothing twice, and gives all back after the last sibling was released | `last-reference` |
| A side that isn't stored, an empty index, none at all | Nothing changes, and no new identity is used | `nothing-there` |
| **Conflicting versions,** made by CA31L's own clear | Each is given back by its own sessions. The other one stays, also if its session is named | `conflict` |
| The same history with thrifty clears | No conflict, and five places instead of six | `no-conflict` |
| **A clear that comes too early** | The next request finds no room. After the release the clear helps | `hurts` |
| Each of a family asks alone, one after the other | Nothing is ever given back | `one-by-one` |
| Names that nobody has, no budget | Refused, or nothing changes | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| Two of three free the index | `SubsetFrees`: three places stay |
| Nobody asks who keeps the index | `not-asked`, `KeeperRobbed`: a session that wasn't named loses its places |
| A copy for one member gives places back | `copy-costs`, `CopyFrees`: one place more is charged |

**Tested by hand, not in CI.** Eight faults were put into copies of `Thrift`, and Agda refused the proofs, or for the last one the controls: a keeper that isn't counted, a clear although somebody keeps the index, a clear that gives nothing back, a smaller index with the old identity, one that only the session that asks gets, siblings that get the old index again, another reply, and a named session that is counted as a keeper. The last one is safe, since it only makes clears rarer. So no theorem rules it out.

## 5. Compiled

**8,540 histories with 204,960 acts agree** with an account in Python that keeps a set of places for each entry. Compared are what is told, the charge, and each session's family, entry and places after each act. The words are also the same if each session that asks clears for itself, with room for everything. 1,246 clears by several sessions and 1,933 by an only one give places back. 1,578 are left because another session keeps the index, and 3,698 because nothing would be given back. After 707 clears the family has several indexes. A clear that ignores the keepers is noticed in 559 histories.

**The work of choosing.** Counted is how often a session, or the end, is met when keepers are counted, how often one is met by CA30K's search for an identity, on which CA31L's clear depends, and how often a path of the request is looked at:

| Sessions | History, replies only | Way | Choosing | Searches | Paths |
| ---: | --- | --- | ---: | ---: | ---: |
| 256 | All ask, then 2,048 lookups | Each for itself | 0 | 13,948,160 | 411,714 |
| | | Thrifty | 65,536 | 0 | 1,602 |
| | | All named | 256 | 0 | 3,204 |
| | 2,048 clears, a sibling keeps the index | Each for itself | 0 | 64,083,200 | 1,602 |
| | | Thrifty | 524,288 | 0 | 1,602 |
| | One asks, the siblings go, another family | Each for itself | 0 | 256 | 3,204 |
| | | **Thrifty** | 256 | 2,048 | **3,282,498** |
| | | Thrifty, after the releases | 1 | 1 | 3,204 |
| | | All named | 256 | 1 | 3,204 |

Choosing takes one pass over the sessions for each clear. For each session with this entry it also passes over the names that were given, so naming all of a large family in one clear compares about n² / 2 names. That isn't in the table. CA31L's clear adds up the charge of all others, which can take n² steps by itself.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In brackets the charge is told before each reply:

| Sessions | History | Each for itself | Thrifty | All named |
| ---: | --- | ---: | ---: | ---: |
| 2 | All ask, then 2,048 lookups | 48 (49) | 46 (46) | 45 (57) |
| | 2,048 clears in vain | 10 (11) | 8 (10) | |
| | One asks, the sibling goes, another family | 46 (47) | 1,304 (1,330) | 48 (47) |
| 32 | All ask, then 2,048 lookups | 69 (86) | 49 (50) | 47 (53) |
| | 2,048 clears in vain | 26 (39) | 11 (17) | |
| | One asks, the siblings go, another family | 48 (53) | 1,336 (1,331) | 47 (49) |
| 256 | All ask, then 2,048 lookups | 386 (1,188) | 62 (88) | 59 (80) |
| | 2,048 clears in vain | 707 (1,409) | 29 (55) | |
| | One asks, the siblings go, another family | 52 (57) | 1,331 (1,322) | 51 (56) |

About 45 ms of the histories with lookups are reading, 2,048 lookups and printing, in each way. With two sessions the ranges overlap except in the history that hurts. Live data are 2.8 MB at most, for CA31L's 256 indexes, and at most 1.8 MB otherwise. Starting and stopping alone take 0.65 ms. No run was stopped or skipped. Ranges, allocation and live data are in [`times.txt`](../../agda/ca32l/times.txt), the counts in [`recorded.txt`](../../agda/ca32l/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca32l/raw.csv).

## 6. Limits

- **A clear that does nothing isn't remembered, and the reply doesn't say so.** `cleared` is told in both cases, so that the words stay CA31L's. A caller can see the charge.
- Members that ask one after the other never free anything. They must be named together, or the others released.
- One clear is about one index, the one of its first session. For several versions, or several families, several clears are needed.
- The bits of a clear speak about the request of the first session.
- Another session can't tell by itself whether it is the last one that keeps an index.
- The charge is computed from all sessions, as in CA31L. CA31S's table would give the number of references at once. That is CA32S.
- Counts, times and memory are measured, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32l/run.py record'`, then `measure 7 agda/ca32l/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca32l/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca32l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Offer the clear that names its sessions,** and use it where one caller owns a family. It gives the places back at once, keeps the family together, and was never clearly slower.
2. **Don't turn every clear into a thrifty one by itself.** If a sibling is about to go, the wish is lost, and the places stay taken. If the callers are independent, CA31L's clear is the safer one when room is short.
3. **To clear thriftily without a common owner, clear after the siblings were released.**
4. A clear that is remembered until the last keeper goes would remove the case that hurts. It needs a wish for each session, with its part, and a rule for when a lookup takes it back. That is left as a question, not a proposal.

No decision of Tim's is needed for this step to land.
