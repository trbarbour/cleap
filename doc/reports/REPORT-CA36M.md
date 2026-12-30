# Report: step CA36M (the credit from the beginning of a trace)

30 December 2026 · Claude for Timothy Barbour · Brief CA36M in `doc/TASK-AGDA-CA36.md` (#1571) · Trace [`doc/trace/CA36M.md`](../trace/CA36M.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36M/`](../../agda/clients/CA36M), [`agda/test/refused/CA36M/`](../../agda/test/refused/CA36M), [`agda/ca36m/`](../../agda/ca36m)

## 1. Answer

A saved search is at number T, at the desk that declines a page if the number at which it begins isn't free. CA35M gave the credit for a list of pages if the whole trace from T on is known, and a bound by the caps if nothing is. Here the first j bits are known, and perhaps the end of the search.

**The credit is that of the trace that begins so and has no further answer.** It is enough for every search with this beginning (and this end, if one is given).

**It is the least such credit, also among real searches.** Take any tree, any first limit, any T and any j.

- If the search isn't over at T + j, another tree gives the same replies up to there and needs all of the credit.
- If its end is known, another tree gives the same replies up to there, ends at the same transition, and needs all of the credit.

A reply here is all that a client sees of one transition: its answer, if any, and the status. So no caller can plan with less from what it has seen.

**Where the credit isn't the least:** if someone states an end that they don't know to be right, or hides one that they have seen. The credit is still safe for every search that fits. Two examples are proved: a search whose very first transition gives an answer is over with it, and no search is over after exactly 2 transitions (section 6).

**What a beginning is worth.** Only answers among the known entries save credit, or a known end. Entries without an answer save nothing. Each entry costs a transition, and the first one the replay to T besides. In section 5 recording costs 71 transitions and saves 19 units. So use a beginning that is there already, and don't record one for this purpose, unless the caps are far too high.

## 2. How it works

`CA36M.Partial` has the part that runs. The desk and its caller are unchanged.

| Function | What it gives |
| --- | --- |
| `reserve T entries end pages` | the credit, or `nothing` if the end is before the last known entry |
| `planned` | at how many transitions each page stops at the latest |
| `to-record T entries` | what the entries cost: T and one for each |

The missing part isn't written out. A page that has used up the known entries takes the rest of its cap, or what is left to the end. So the work is one step for each known entry and for each page.

## 3. What is proved

For all lists of pages, also with quotas of 0.

| Statement | Name |
| --- | --- |
| The plan is that of the trace that goes on without an answer | `Worst.is-filled`, `no-end` |
| No trace with this beginning, and this end if there is one, needs more | `safe`, `safe-credit` |
| The trace without a further answer is one of them, so nothing less is enough for all | `is-one`, `least` |
| An impossible end has no plan, and no trace | `no-such` |
| To know more entries, or the end, never raises the credit | `with-more` |
| Nothing known: CA35M's bound by the caps. Entries without an answer: the same bound | `no-entries`, `only-silence` |
| No entry, but the end: at most T + the end. All known: CA35M's exact credit | `with-end`, `all-known` |
| **Other trees may be in all places that are left after n transitions.** Some tree comes to just these with the same replies on the way | `Same.back` |
| So there is a tree with the same replies up to n and the same end, and without an answer in between | `quiet` |
| And if the search isn't over, one without an answer for as many transitions as one likes | `long` |
| The credit is enough for the search itself | `Real.enough` |
| Some tree with the same replies needs all of it, without an end and with one | `worst-open`, `worst-ended`, `least-open`, `least-ended` |
| At the desk all pages come with it, for every client of Saved, all stores and all ways to write | `Right.all-come` |
| Whoever is told all pages had what the search needs | `Right.needs-it` |

`Right.all-come` has CA35M's other premises: commands, new transitions, and room.

**Not proved:** which ends are possible for a given beginning, the least room, time, and live data.

## 4. Small cases

T is 8, and the trace of CA33M's search from there is no no no no no no yes no yes no. The pages want one answer within 4. All numbers are written by hand in `Controls`.

| Known | Three pages need | |
| --- | ---: | --- |
| nothing | 24 | the caps |
| nothing, but the end 5 behind T | 21 | |
| six entries | 24 | no answer among them |
| seven entries | 23 | the seventh is an answer |
| all ten and the end | 23 | CA35M's exact credit |
| seven entries, and an end after 6 | none | impossible. An end after 7 is possible |
| five entries, the only answer is the third | 23 | |
| five entries, the only answer is the fifth | 21 | as many answers, and another credit |

- **Quotas of 0** make nothing, and use no entry (`quota-zero`).
- **All entries, without being told that the search is over:** five pages need 29, and 26 with the end (`end-not-told`).
- **Two searches of five transitions** (`Closed`), written by hand. After two transitions they can't be told apart. From 1, with one entry and the end known, the plan says 6. The one needs 5 and the other 6. At the desk three pages of the one come with 5, and only two of the other, for all pairs of stores.
- **Cost:** seven entries save one unit in the first example and cost 15 (`not-worth-it`). With caps of 1,000 they save 993 (`worth-it`).

**Checks that must fail,** each with an accepted neighbour in the same file: `OneUnitLess`, the credit of the first search for its twin. `EndTooEarly`, an end before the last entry. `SameTotals`, the credit for an answer at the fifth place, for one at the third.

**The slow closed proofs are in `Closed`,** which no module imports. It is one of the roots in `agda/ca36m/roots.txt` and in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped there: `2 != 3`.

## 5. The compiled client

`run.py check` has no rule for the worst case. It writes out all completions of a beginning, and takes the most that any needs by CA35M's second count. For the desk it uses CA30M's model, which has no rule for credit. No proof is compiled in.

- **60 lists of pages, each with 31 beginnings and 9 ends:** 5,883 of them, drawn, were asked of the client. It gives that most, and refuses just the ends that no completion has. In 899 of all cases another beginning with as many answers has another credit.
- **300 plans in real searches.** The client records the beginning and plans with it. The least credit with which the model of the desk sends all pages, found by trying each, is never more than the plan. For the search that goes on without an answer it is just the plan. In 42 the search itself needs less.
- **566 other runs** print what is expected, among them the desk with just the credit that was planned.
- **Transitions, as GHC counts them,** from 50 in a search of 126 with answers after 33, 71 and 104, for three pages of one answer within 40:

| Known entries | Transitions to get them | Credit | Transitions of the desk | Both |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 180 | 126 | 126 |
| 20 | 70 | 180 | 126 | 196 |
| 21 | 71 | 161 | 126 | 197 |
| 53 | 103 | 161 | 126 | 229 |
| 54 | 104 | 154 | 126 | 230 |
| 76 | 126 | 154 | 126 | 252 |

To plan takes no transition. **The desk's work is the same with every credit,** if all pages come. What a beginning saves is credit that is set aside, and not work.

**Time and memory.** T is 56,811, with five pages of one answer within 10,000. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 3 ms (3 to 4). Stores are lists. No run was stopped by a limit. All samples are in [`agda/ca36m/recorded/`](../../agda/ca36m/recorded).

| Known entries | Answers among them | Credit | Record them: median ms (range), MB | Plan: median ms (range), MB | The pages: median ms (range), MB |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 153,622 | | 4 (3 to 4), 0.1 | 337 (310 to 522), 672 |
| 1,000 | 0 | 153,622 | 266 (257 to 280), 600 | 4 (4 to 5), 0.4 | 320 (306 to 429), 672 |
| 5,000 | 2 | 137,898 | 294 (281 to 349), 657 | 5 (4 to 5), 1.7 | 317 (311 to 441), 672 |
| 10,690 | 5 | 122,174 | 325 (311 to 396), 762 | 5 (5 to 7), 3.4 | 368 (316 to 469), 672 |

The ranges for the pages overlap. MB are allocated. The most live data, from a separate run in which every collection is a complete one (`-G1`), was 0.8 MB for recording, 0.3 MB for planning and 0.5 MB for the pages.

## 6. Limits

- **An end that no search has.** With one answer as the only entry from 0 and no end, the plan for three pages is 5 (`told-too-little`). But such a search is over (`answer-first`), and its end is known to whoever saw the status. With that end the plan is 1. In the same way nothing is over after exactly 2 transitions (`not-two`). A caller that passes on what it saw never meets this.
- The entries belong to one query, one first limit and one T. Nothing here checks that someone's entries are right.
- The theorem allows any tree. A caller that knows more about its query, such as how its tree looks, might plan with less.
- One family of queries for the runs, and one compiler.

## 7. Recommendation

1. Plan with `reserve` where a beginning is there already, for instance from pages that were read earlier. It is never worse than the caps.
2. Pass on the end if the status said `exhausted`.
3. Don't record a beginning only to plan. The desk does the same work, and recording comes on top.
4. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca36m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 001d878051e87f7514eb0b44309bd2989dde4260`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca36m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
