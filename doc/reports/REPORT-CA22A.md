# Report: step CA22A (a way back to a saved place without the old answers)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22A in `doc/TASK-AGDA-CA22.md` (PR 753) · Trace [`doc/trace/CA22A.md`](../trace/CA22A.md) · Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8` · Sources [`agda/clients/CA22A/`](../../agda/clients/CA22A), [`agda/test/refused/CA22A/`](../../agda/test/refused/CA22A), [`agda/ca22a/`](../../agda/ca22a)

## 1. Answer

**Laziness removes the old page, but not the old answers.** A client that goes back to a saved place asks for all the old answers again and never looks at them. The compiled program then never puts them in order. It does hold them, unordered, until the way back ends.

**A way back that drops each answer at once leads to the very same session.** This is proved for every tree, first limit and number of transitions. Every later request then has the same reply.

**The gain depends on the search.** Depth first, past 65,535 different answers, the most live data fell from 6.3 MB to 0.04 MB. By rounds from the limit 0 the waiting choices take about 14 MB, and there was no clear gain. The way back took 10 to 24 % less time in all five loads, and allocated 31 to 42 % less.

## 2. What is proved

`rs` is any history from the beginning, and `spent rs` its number of transitions (CA19J). Names are in `CA22A.Exact`.

| Statement | Name |
| --- | --- |
| For every number, the session is the one that CA20J's `replay-all` leaves | `same-as-replay` |
| The number `spent rs` gives back the session that `rs` left | `back-again` |
| So every later list of requests has the same replies and leaves the same session | `goes-on` |
| From any session, it is the one after so many of CA19J's transitions | `is-stepped` |
| A number past the end gives a search that is over. It isn't refused | `past-the-end` |

[`CA22A.Replay`](../../agda/clients/CA22A/Replay.agda) has one new loop. Each turn calls CA14G's own transition with no answers, and drops the answer that it may give. `is-stepped` holds because the answers held never decide what comes next.

## 3. Smallest separating example

The tree `deep` has the answers 2 and 1, after 3 and 8 of its 9 transitions. A client goes back and asks for one answer.

| Place | Next answer |
| --- | --- |
| After 2 transitions | 2 |
| After 3 | 1 |
| After 6, in the gap between the answers | 1 |

So one transition too many or too few can show. The refused file `FreeRound` has a way back that doesn't count the opening of a round. For the same number it goes one transition too far and loses an answer. Its twin, with the right loop, is accepted.

## 4. Controls

In `CA22A.Controls`, written by hand, and in [`agda/ca22a/run.py`](../../agda/ca22a/run.py).

| Case | Where | Result |
| --- | --- | --- |
| Equal answers | `equal-values`, tree c | Between the two 7s, the second comes once |
| A gap of failures | `in-the-gap`, tree h | Gone on from inside the gap |
| The beginning, the end, and past the end | `beginning`, `not-noticed`, `run.py` | Past the end is the same session as the end |
| A number from outside | `refused-there` | CA20J's `resume` refuses 10 for this tree. That check isn't in the new path |
| A way back that prints the old answers again | `run.py`, way e | Seen in the text and in the counts |
| A way back that only goes through them | `run.py`, way f | The text is right. Only the counts show it |

## 5. The compiled program

`run.py check` passed. In 655 runs both ways printed what a separate model in Python expects, or refused a malformed request. For the trees c and k they started from every place, and from two past the end. No proof is compiled into the client.

**What GHC counted**, without its optimiser. Openings of rounds aren't in these numbers. The last column has one for each answer put in order, and one for each list.

| Place | Way back | Transitions | Answers put in order, and lists |
| --- | --- | --- | --- |
| 256 equal answers, depth first, after 400 transitions | Ordinary | 409 | 6 |
| | Without the answers | 409 | 6 |
| | Wrong: goes through the old answers | 409 | 205 |
| | Wrong: prints them again | 409 | 205 |
| A gap, after 300 | Ordinary | 342 | 1 |
| | Without the answers | 342 | 1 |

The 6 are the five answers of the new page and its list. So both right ways do the same search work, and neither rebuilds the old page. These counts don't show the unordered answers. The memory does.

**Cost.** One answer is asked for after the way back. Seven rounds after a warm-up, the two ways interleaved, a new process each time. The time is that of the whole process.

| Load | Way back | Median ms (least to most) | Allocated MB | Most live MB |
| --- | --- | --- | --- | --- |
| 65,535 equal answers, depth first | Ordinary | 25 (24 to 25) | 50.4 | 1.60 |
| | Without the answers | 19 (19 to 19) | 30.0 | 0.04 |
| 65,535 equal answers, rounds from the limit 0 | Ordinary | 49 (48 to 50) | 52.5 | 14.20 |
| | Without the answers | 37 (36 to 40) | 32.1 | 14.39 |
| 65,535 different answers, depth first | Ordinary | 93 (93 to 94) | 71.9 | 6.30 |
| | Without the answers | 78 (77 to 78) | 41.5 | 0.04 |
| 65,535 different answers, rounds from the limit 0 | Ordinary | 118 (118 to 121) | 74.0 | 13.97 |
| | Without the answers | 106 (105 to 107) | 43.6 | 13.70 |
| A gap of about 2^17 transitions without an answer | Ordinary | 75 (72 to 79) | 64.0 | 19.90 |
| | Without the answers | 66 (64 to 70) | 44.1 | 19.37 |

- **The most live data fell only where the held answers were most of it.** Depth first, little else is live. An answer is 24 bytes in the list, and more if its value is still to be computed.
- **By rounds from the limit 0, the waiting choices and the explored tree are most of it.** Those belong to the search. The small differences there, in both directions, are no finding.
- **About 155 bytes less are allocated for each transition**, also in the gap, where no answer is found. So most of that saving isn't the answers. The likely reason is that the new loop keeps no count of answers and no quota beside the state.

[`recorded/`](../../agda/ca22a/recorded) has the raw times. The most live data come from runs of their own with frequent collections, `-G1 -A256k -F0.1`, which aren't timed. Built by the pinned Agda with GHC's flag `-rtsopts`, and for the counts also `-O0 -prof -fprof-auto-top`. The helper stops a run at its limits of time and memory, and none was stopped.

## 6. Limits

- The list store, finite trees and steps of one.
- The number must be one that this very search spent. A larger one is accepted, and gives a search that is over.
- All old transitions are still made again. Only what is kept on the way is less.
- Time, allocation and live data are measurements of one compiler and these loads. The theorems say nothing about them.
- The values of the old answers were never computed here in either right way. A client that needs them wants the ordinary replay.

## 7. Recommendation

1. **Use this way back in a client that trusts its own number.** It is short, proved equal, and was never slower here.
2. **Expect less memory only from a search that is depth first, or nearly so.** By rounds, the waiting choices are most of what is live.
3. **Keep CA20J's `resume` for a number from outside.**
4. If the shared session gets a way back at all, this is the one to offer. That is a change of its own.

## 8. Reproducing this

- `cd agda/clients && agda CA22A/Exact.agda && agda CA22A/Controls.agda`
- `agda/caf2/run.sh roots $(cat agda/ca22a/roots.txt)`
- `python3 agda/ca22a/run.py check`, and `python3 agda/ca22a/run.py measure DIRECTORY`
- `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8`
- `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`

All run in the shell of `agda/toolchain.nix`. The third is run by hand. CI runs the last one's eight parts.
