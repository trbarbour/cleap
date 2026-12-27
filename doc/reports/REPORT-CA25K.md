# Report: step CA25K (which page probes suffice)

26 December 2026 · Claude for Timothy Barbour · Brief CA25K in `doc/TASK-AGDA-CA25.md` (PR 927) · Trace [`doc/trace/CA25K.md`](../trace/CA25K.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25K/`](../../agda/clients/CA25K), [`agda/ca25k/`](../../agda/ca25k), [`agda/test/refused/CA25K/`](../../agda/test/refused/CA25K)

## 1. Answer

Two saved searches are kept as snapshots, on any stores. Each probe asks one of them, always from the same place, and the caller wants CA24C's least budget that tells them apart, up to q transitions.

**Page equality is not monotone in the budget.** Two pages can differ for 2 transitions and be equal for 3 and for all more. So a later page proves nothing about an earlier one, and halving on page equality is wrong.

**How many probes are needed depends on whether a reply says what it cost:**

| A reply shows | Enough, for each snapshot | Needed in the worst case, for each snapshot |
| --- | --- | --- |
| The answers, and whether the search is over | q + 1: the pages for 0, 1, ..., q | q |
| The same, and the number of transitions | One more than there are answers within q: the first answer, the first two, ... | As many as there are answers |

All four are proved, for callers that may choose each request by all replies so far. The gap of one is the look at the beginning in the first row, and the last look for a further answer in the second.

**So ask for the count.** The shared session reports it already. For a search with 10 answers within 1,000 transitions, 11 probes of each snapshot are enough in place of 1,001.

## 2. The two procedures

`by-pages` compares the pages for 0, 1, 2, ... transitions, each for as many answers as transitions, and stops at the first that differs. The page for 0 is the look at the status: it is the only one that shows that one search is over already, and the other only after a transition without an answer.

`by-answers` asks both for the first k answers within q, for k = 1, 2, .... At the first replies that differ, the smaller of the two costs *is* the least budget. If the replies are the same and have fewer than k answers, there is no difference within q. It needs no look at the status, since the costs show that too.

## 3. What is proved

For any two sessions of either store. Nothing is asked of a session.

| Statement | Name |
| --- | --- |
| Each probe is answered by the notes of the snapshot | `Reading.look-is`, `look-counted-is` |
| `apart`, read from the notes, is no difference or CA24C's least budget | `Right.no-place-same`, `first-place` |
| Both callers find just that | `Right.pages-find`, `answers-find` |
| Their number of probes | `Right.pages-few`, `answers-few`; for each snapshot `Costs.pages-each`, `firsts-each` |
| Without a count: for every q there is a snapshot with q variants, each with other notes within q, so that any caller with fewer than 2q probes of both sides gives the same result for some variant and for the snapshot | `Needed.pages-needed`, `exchange-differs` |
| With a count: the same for n answers within 2n transitions, and fewer than 2n probes | `Needed.answers-needed`, `early-differs` |
| Notes that differ stay different when the budget grows, and so do pages with different answers at one position | `Monotone.notes-stay`, `clash-stays` |

The last row is what is left of the conjecture. A page can become equal again only while one page's answers begin the other's: what is late there is a place, or the end, and never a value.

**Why so many are needed.** The snapshot is a search that gives no answer, one, none, one and so on, always the same answer. A variant exchanges two neighbouring transitions. Only a request that stops just between the two shows it, so each probe tells at most one variant (`Blind.misses-one`).

## 4. Transitions, and replays on their own

A probe makes at most q transitions (`Costs.made-few`). If each probe begins with the stored number T again, it makes T more, and nothing else changes (`with-replays`):

| For each snapshot | Kept | Opened again for each probe |
| --- | --- | --- |
| p probes | T once, and at most p · q | p · T, and at most p · q |

By pages the probes themselves make at most 0 + 1 + ... + q. A caller that *goes on* with a session, and doesn't begin at the snapshot again, needs only q transitions in all, by CA24C's `steps`: a look and q requests. So fresh snapshots are worth their price only where a caller can't go on, for instance because each request comes with a stored number.

## 5. Controls

By computing, for all four pairs of stores (`Controls`):

- **Delayed equal yields.** The answer 7 after two transitions, and after three. The pages differ for 2 transitions only.
- **Over at the beginning.** One search is over, and the other after a transition without an answer. The pages differ for 0 only.
- **Equal again, and then different for good.** The pages differ for 3, are equal for 4, and differ from 5 on.
- **A caller that is wrong on purpose** halves on page equality. It finds nothing in the first example and 5 in the third, where 3 is right.
- **The hard snapshots are places of real searches** (`reached`, for q = 3).

Refused files: a page that should still differ for 3 transitions, the caller that halves, and one that leaves out the look at the beginning.

`ca25k/check.py` is a model of its own, with a string for each search. Of 66,066 pairs of short searches with a difference, 6,565 are equal again later, and 485 differ at one budget only. Both procedures were right for 87,846 questions, within the bounds.

## 6. Limits

- **The bound for replies without a count is for the worst case.** The answers on a page do show more than equality. The number of answers of *one* snapshot only grows with the budget, so a caller can halve for the place of each answer. In the model that takes 148 probes of both snapshots for 10 answers within 1,000 transitions, where `by-pages` makes 2,002, and nothing is gained with an answer every second transition. This isn't proved in Agda.
- The hard snapshots are given as sessions. That a search comes to each of them is computed for q = 3, and not proved for all q.
- A caller of `by-answers` may meet many answers. Then `by-pages` isn't better: there are at most q answers within q.
- Only probes and transitions are counted. Nothing was compiled or timed.
- Answers must have decidable equality for the callers. The bounds from below don't need it.

## 7. Recommendation

1. **Compare snapshots by counted requests,** `by-answers`, where the caller has to begin at the same place each time.
2. **Where it can go on with a session, use CA24C's `steps`.** That is cheaper than any probes of a fresh snapshot.
3. Never conclude from equal pages that smaller pages are equal.

## 8. Reproducing this

- `python3 agda/ca25k/check.py`
- `agda/caf2/run.sh roots $(cat agda/ca25k/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`
- `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda. No proof depends on the Python model.
