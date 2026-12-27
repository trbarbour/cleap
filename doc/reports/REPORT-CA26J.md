# Report: step CA26J (hard probes from real searches)

26 December 2026 · Claude for Timothy Barbour · Brief CA26J in `doc/TASK-AGDA-CA26.md` (PR 975) · Trace [`doc/trace/CA26J.md`](../trace/CA26J.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26J/`](../../agda/clients/CA26J), [`agda/ca26j/roots.txt`](../../agda/ca26j/roots.txt), [`agda/test/refused/CA26J/`](../../agda/test/refused/CA26J)

## 1. Answer

**The hard pairs are real, for every size.** More is true: *every* finite pattern of answers and silent transitions is what some real search shows from some place on. So nobody has to make up a session to get a hard example.

Take any beginning p, any answer v and any rest r. There are two searches, with the same first limit and the same stored number, whose places show

- x: p, then v, then a silent transition, then r;
- y: p, then a silent transition, then v, then r.

Let i be the number of transitions in p, and a the number of its answers. Ask both places for k answers within w transitions. **The replies differ exactly if**

| Quota | Answers wanted | And | What differs |
| --- | --- | --- | --- |
| w = i + 1 | k > a | | The answer v |
| w ≥ i + 2 | k = a + 1 | r is empty | Only the status: y is over with this answer, and x isn't |

So a page for as many answers as transitions tells them apart for i + 1 transitions, and for no larger number.

The second row is easy to miss. At the very end, asking for just the right number of answers works with any larger quota, while asking for more doesn't.

## 2. How a search is made for a pattern

Each letter becomes a leaf: an answer, or a failure. The leaves hang on a comb of choices with different names. On the way down each choice puts one leaf aside, without an answer. A last failure ends the way. After that the leaves are read one by one. For n letters the place has the stored number n + 1.

`Reached.at-place-is` proves this for every pattern, budget and store, from the first transition of the search. So x and y are places of `by-rounds-in`, reached by one request.

The beginnings of the two searches are a hard pair too (`Pairs.Beginnings`): the same exchange, n + 1 silent transitions later.

## 3. What the rules forbid

A search can't show every pattern *from its beginning*. Count the subtrees that a session holds, and those that wait for the next round twice. An answer uses one up, and a silent transition adds at most one. While the search isn't over, there is at least one. So:

- after T transitions a search holds at most T + 1 (`Owed.after-so-many`), and what it shows from there is bounded by that;
- no search begins with an answer and goes on (`no-answer-first`). So the exchange can't be at the beginning of a fresh search. Some silent transitions have to come before.

This condition is necessary. That it is also enough at the beginning isn't claimed: "silent, v, over" meets it, but by hand I find no fresh search that shows it.

## 4. What is proved

For any two sessions, each of either store, that show the two patterns. `Places` and `Beginnings` are such pairs for all p, v and r.

| Statement | Name |
| --- | --- |
| Every pattern is met, on either store, and no answer comes before it | `Reached.at-place-is`, `nothing-before`, `beginning-shows` |
| The requests of the table tell, and no other single request does | `Pairs.told-by`, `not-told` |
| Pages for w answers within w ≥ i + 2 transitions agree | `larger-pages` |
| No caller with at most i transitions sees a difference, however it asks | `budget` |
| With more, a caller that goes on always can | `stays` |
| If the reply has its cost, one request for a + 1 answers is enough for each w ≥ i + 2: the costs are i + 1 and i + 2 | `by-cost` |
| If something follows the exchange, one request tells at most one place of it | `Words.one-place` |
| Both searches have one number and one first limit | `Pairs.one-number` |

The last but one is why these pairs are hard: whoever sees no cost and always begins at the same place has to try each place of the exchange with a request of its own.

## 5. Controls

By computing, for all four pairs of stores (`Controls`). The regular pattern gives the answer 7 after each silent transition, three times.

- **The first, the second and the last place.** Each shows for one budget, and not for the next. At the second place one answer isn't enough, and two are.
- **The last place, with nothing after it,** shows for a request for exactly three answers within 9, by the status alone. For four answers it doesn't.
- **The neighbour:** the same place, with more after it. The request for three answers shows nothing.
- **The costs** 3 and 4, for a quota of 9.
- One small search, written out, with its place on the list store and its whole notes.

Refused files: a larger page that should still differ; a page at the last place that should agree in the status; and an answer first with one subtree.

## 6. Limits

- The patterns are finite and end. A search that goes on is covered up to any budget, by a longer pattern.
- The number n + 1 is not the smallest possible. For a pattern that begins with n answers a number near n is needed, by section 3.
- The searches are made for the purpose. How often such pairs occur in a user's programs isn't studied. They are trees, and no source program is given for them.
- Requests are single and from fixed places, but for `budget` and `stays`, which speak of all callers.
- Nothing was compiled or timed: there is no new program here.

## 7. Recommendation

1. Compare snapshots by counted requests, or go on with both sessions. One uncounted page isn't evidence that two places are the same.
2. A lower bound on probes that is proved for sessions with given notes needs no assumption that these notes occur. `at-place-is` gives a real place for each.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`
- `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda.
