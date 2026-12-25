# Report: step CA19L (a replay hit on a real workload)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA19.md`](../TASK-AGDA-CA19.md), CA19L · Trace [`doc/trace/CA19L.md`](../trace/CA19L.md) · Base `c353322` · Sources [`agda/clients/CA19L/`](../../agda/clients/CA19L), [`agda/test/refused/CA19L/`](../../agda/test/refused/CA19L), [`agda/ca19l/`](../../agda/ca19l)

## 1. Answer

**A replay is safe and fast where it applies, and an ordinary search almost never lets it apply. I recommend against a shared cache.**

The query is CA10F's generated `loose p`, two numbers with separate draws. Its search goes through the tree of the second number again for every first number, each time under other decisions. For `p = 60` that is 61 times.

- **If a client gives every caller the same limit, all 60 later callers fit the first one's record.** The whole run takes 87 ms instead of 1,098 ms, with every check made.
- **Inside one search with one limit, the first record fits none of them.** Each first number leaves another part of the limit for the second number, and a record is good for one limit only. Only the last two callers have the same amount left. Recording at each miss doubles the time, from 1,096 to 2,165 ms.

Recording costs about as much again as searching, so a record pays from the second hit on. Checking costs about 1 ms for each caller here, against 18 ms for a search.

## 2. The workload

`Query.split-tree` says for every bound `p` that the generated tree is the tree of the first number with that of the second one below each answer. It holds by `refl`, so nothing was rewritten to make a repeat. `searched-again` says that the search of the pair is then one search of the second tree for each answer of the first.

The second tree has 1,891 answers for `p = 60`, but only 120 different keys. All 1,890 questions of a round come down to 120 kept ones. That is why the check is cheap: the source draws from `upTo m` for each bound `m`, and these draws share their keys.

**A second generated query, where nothing fits.** In CA10F's `triangle p` the second number is a draw up to the first one. The same tree is again below every first number (`split-triangle`, also by `refl`), but it reads the keys that its callers have decided. Those differ between any two callers, so no record serves another one. That is a closed case for `p = 2` (`none-fits`), and the script counts no hit of the first record for `p` up to 4 and for 60.

**Searched inputs.** I looked at the generated queries of CA10F only, `loose`, `triangle` and `upTo`. The last is one draw and has no repeat. The generated queries of other steps are not searched, and equal subtrees weren't looked for by machine.

`run.py opportunity` counts the callers that fit, for `p` from 2 to 32 and three limits each. With equal limits all of them do. With what is left of one limit the first record fits none, and exactly one pair of neighbours is alike.

## 3. The contract

A `Kept t n` belongs to one tree and one limit by its type. It holds CA18E's `first n δ t` and the questions of that round, each once.

For every finite tree, limit, recorded caller and new caller, and a quota that finishes the round:

| Statement | Name |
| --- | --- |
| The state from the record, or from a search if the caller doesn't fit, is the state of the caller's own search | `serve-right`, `hit-right` |
| So anything asked of it next is answered the same, with any later limits and quotas | `same-request` |
| What a miss records can serve that same caller, without a second search | `miss-recorded` |
| With two recorded rounds, the state after the second one is right for any caller and any step | `serve-both-right` |

**The deferred work.** `serve-both` reads the second page only if the caller answers the questions of both rounds alike and takes the recorded step. Then the choices that waited between the rounds are the same, apart from the caller's own decisions. Otherwise it goes on from the first round by searching.

The proofs use CA18E's `first-replayed` and `next-replayed`, CA16C's `test-sound` and `once-sound`, and CA14G's machine `Keep`. None was changed.

**Smallest separating example** (`Controls`, sections 4 and 7, for `loose 2`): with limit 1 the round doesn't ask for the key `value₂`. A caller that has decided it fits the first page. Its next round has the answers 2, 0, 0, and the recorded one has 2, 0. The same example refutes copying the recorded caller's path.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms, `p = 60`. The ranges are in `recorded/measured.txt`, and every sample in `recorded/samples.csv`. Times include a few ms to start the program. "Record" keeps the first caller's round. "Replace" records again at each miss. "Unchecked" is right only where all callers fit, and shows what the check costs.

| Callers | Limit | Hits of the first record | Search | Record | Replace | Unchecked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Of `loose`, equal limits | 30 | 60 of 60 | 144 | 26 | 27 | 11 |
| | 60 | 60 of 60 | 1,117 | 89 | 89 | 37 |
| | 120 | 60 of 60 | 1,098 | 87 | 85 | 35 |
| Of `loose`, what one limit leaves | 120 | 0 of 60 | 1,100 | 1,125 | 2,155 | |
| | 180 | 0 of 60 | 1,096 | 1,118 | 2,165 | |
| Of `triangle`, equal limits | 60 | 0 of 60 | 24 | 25 | 63 | |
| First key decided, by turns | 120 | 30 of 60 | 575 | 562 | 1,490 | |
| Last key decided, by turns | 120 | 30 of 60 | 588 | 588 | 1,580 | |
| The same, the other way first | 120 | 30 of 60 | 613 | 128 | 1,627 | |
| The numbers exchanged: small tree, 1,891 callers | 60 | 1,890 of 1,890 | 1,419 | 693 | 691 | 21 |

- **What a hit saves.** At limit 120 a search takes about 18 ms, a recording 36 ms, and a checked hit 0.9 ms. Nearly all of the hit is the check. Putting the caller's decisions into the state costs too little to see.
- **Hits can be worthless.** With a key decided by turns, half of the callers fit in all three rows. In two of them the record is for the callers whose tree is small, and it saves nothing.
- **A small tree gains less.** With the numbers exchanged there are 60 questions and 61 answers. The check takes 0.35 ms, and the search 0.75 ms.
- **A useless record costs little if it isn't replaced.** Where nothing fits, "Record" is about 2% above "Search" and the ranges overlap.

**A second round**, limit 10 and then 30:

| Callers | Search | First round recorded | Both rounds recorded |
| --- | ---: | ---: | ---: |
| Of `loose` | 144 | 141 | 28 |
| Last key decided, by turns, the other way first | 122 | 120 | 65 |

Nearly all the work is in the second round here, so recording only the first one gains nothing.

**Storage.** The record for `p = 60` and limit 120 has 1,891 answers with 79,360 decisions of their own, and 120 questions. The most live memory, sampled at collections, so each figure is a lower bound:

| `p`, limit | Search | Record |
| --- | ---: | ---: |
| 30, 60 | 0.19 MB | 0.44 MB |
| 60, 120 | 1.14 MB | 2.01 MB |
| 90, 180 | 3.51 MB | 5.35 MB |

**Matched work.** Every engine has the same tree, held for the whole run, and the same callers. Of each state the program adds up the answers, their number, the waiting choices and the decisions in their paths, so rebasing isn't left undone. A first check compares all outputs with an account in Python that shares no code with the program.

**No repeated work in the compiled code.** I counted function calls with GHC's coverage counters (`-fhpc`), for `p = 4` and limit 8, where the tree has 29 nodes. The 5 searches make 145 transitions, which is each node once. A recording goes through the tree twice, once for the answers with their questions and once for what waits (29 calls each). That explains why it costs two searches. The 4 checks make 36 comparisons in place of 116 transitions. With two rounds recorded the counts are the same. This was done by hand and isn't in `run.py`.

## 5. Controls

**Closed cases by `refl`** in `Controls`, on the generated `loose 2` unless noted: the callers and what they are served, a changed key, a key that only the next round asks for, another step, another limit, the callers of `triangle 2`, an old caller's path, labelled replies, and a key that only failures ask for. The last tree is written by hand, since `loose` never fails.

**Seven refused files**, each with an accepted twin: `ChangedKey`, `FailedQuestion`, `NextUnchecked`, `OtherStep`, `OtherLimit`, `OldPath`, `MovedLabel`.

**The compiled program** agreed on 2,767 small requests with the account, 15 of them with results written by hand. Three faults were put into it and noticed: a record read without its check, the old caller's path copied, and labelled replies taken from the first caller.

## 6. Limits

- **Two queries, one host, one build.** Agda 2.8.0.2 of the study's pin, GHC 9.12.4 with Agda's own flags and `-rtsopts`, four processors at 2.1 GHz.
- **Time and memory are measured and not proved.** The measured loop is executable support (`Program`), and the step from it to `hit-right` is by reading: it makes the choice by the same `fits`.
- **Finished rounds only.** The quota has to be enough for a round.
- **The client with equal limits is my construction.** No landed client runs one bounded search for each first number.
- **A finished tree could serve more.** Inside one search with limit 180 every one of the 61 rounds leaves nothing waiting, so the answers are the same though the limits differ. A record that knew the greatest price in its tree could use that. Neither the rule nor its proof is here.
- **The program could avoid the repeat.** The second number doesn't depend on the first, so searching it once and pairing the answers gives the same pairs without any record, if no limit cuts the search. I didn't build that.

## 7. Recommendation

1. **No shared cache.** The savings don't survive in the search that the project has, where the limits or the decided keys differ.
2. **Keep `Kept` and `serve` private to a client** that runs many bounded searches of one tree with one limit. Such a client should keep the first record and not replace it at each miss.
3. **If replay is taken up again,** the next question is the record of a tree that is searched to its end (section 6). It would have to be compared with searching the second number once.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca19l/run.py check'`, and `measure 7 raw.csv`, `memory`, `fault`. Each takes two to six minutes. `python3 agda/ca19l/run.py opportunity` needs no Agda.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca19l/roots.txt)`. Inventory: `agda/caf3/inventory/CA19L.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh`. All eight parts and the audit of the three roots passed on this baseline.
