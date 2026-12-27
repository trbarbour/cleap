# Report: step CA28S (the probe for one more answer is needed)

27 December 2026 · Claude for Timothy Barbour · Brief CA28S in `doc/TASK-AGDA-CA28.md` (PR 1037) · Trace [`doc/trace/CA28S.md`](../trace/CA28S.md) · Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de` · Sources [`agda/clients/CA28S/`](../../agda/clients/CA28S), [`agda/ca28s/`](../../agda/ca28s), [`agda/test/refused/CA28S/`](../../agda/test/refused/CA28S)

## 1. Answer

A caller compares two searches from their beginning. Each reply has its cost, and the caller wants the least number of transitions, up to q, that shows a difference. **For n answers it needs n + 1 probes of each side, and n + 1 are enough.** CA25K and CA27J had left a gap of one: n needed, n + 1 enough. The proposal of the review closes it, and all its steps hold.

**A promise of the number of answers doesn't help.** The review took this for a different problem, since its last search has one answer more. Another last search has just n answers and is over one transition later, and it takes the same probe to see. What does help is to know as well that neither search is over within q:

| What the caller knows beforehand | Probes of each side in the worst case | By |
| --- | --- | --- |
| Nothing | **n + 1** | `Needed.needed`, `no-more` |
| Each has just n answers | **n + 1** | The same, with `goes-on` |
| Each has just n answers within q, and goes on after q | **n** | `Promised.promised-find`, and CA27J's `answers-needed-fresh` |

The first two rows are for n ≥ 1, on any two stores.

## 2. The searches

Take n ≥ 1 and q = 2n + 1. The search gives no answer, and then n times the answer v and none. Then it is over. These are its n + 1 changes, on either side:

| Change | First difference | Requests that show it, k answers within w |
| --- | --- | --- |
| Answer j one transition later, j = 1 … n | 2j | w = 2j and k ≥ j, or w > 2j and k = j |
| The last transition: one more answer (`one-answer-more`) | q | w ≥ q and k > n |
| The last transition isn't the last: none after it too (`goes-on`) | q | w ≥ q and k > n |

Only one of the last two is used at a time. All these words are searches from their beginning, by CA27J (`steady-fine`, `changed-fine`).

## 3. The proof

1. **One request shows one change at most.** All other changes leave its whole reply as it is: answers, status and cost (`Pairs.replies-alike`, `Needed.same-reply`).
2. **So fewer than n + 1 probes of a side leave a change there unseen** (`Unseen.misses-here`). Then every reply is the same, so every later request is the same, and the result is too (`Needed.missed`).
3. **But the change is a difference within q** (`differs`). A caller that is right for the search against itself and against its changes on that side has made n + 1 probes there (`needed`).
4. **CA25K's `by-answers` is right for any pair**, and on this one makes just n + 1 probes of each side (`no-more`).

This is a little more than was asked. The bound holds for each side alone, so more probes of one side don't save any of the other. And the caller has to be right only for these pairs.

## 4. With both promises

If both searches have n answers within q and go on after it, the reply to the probe n + 1 is known: the same answers, q transitions, and not over. So it can be left out, for any two sessions of either store (`promised-find`, `promised-few`). CA27J's searches that need n probes keep both promises (`hard-promised`), so n is exact too.

## 5. Checks

By computing, on both stores or all four pairs of them:

| Case | What is seen |
| --- | --- |
| n = 1, q = 3 | 2 probes of each side; the changes are found at 2 and 3 |
| n = 2, q = 5, with the last answer later | 3 probes; the changes are found at 2, 4 and 5 |
| Quota 9, beyond the word | Two answers wanted: a later answer doesn't show. One wanted: cost and status show it |
| Just one answer in each | One probe misses the search that goes on (`too-few`) |

- Refused files: the last case, claimed to be right, and a search that begins with three answers after its first transition.
- `ca28s/check.py` is a model of its own. For n up to 30 it tries 87,340 requests, and each shows one change at most. For all pairs of searches of up to 7 transitions, 56,448 questions, `by-answers` is right with n + 1 probes. In the 25,052 that keep both promises n are enough.

## 6. Limits

- The worst case only. Pairs that differ early take fewer probes.
- n = 0 isn't covered.
- The two rows with n + 1 are about searches that are over within q or one transition later. The third row says that this can't be avoided.
- First limits are above the length of the word, as in CA27J.
- Only probes are counted. Nothing was compiled or timed.

## 7. Recommendation

1. Keep `by-answers` as it is. Its last probe, for an answer that doesn't come, is needed.
2. Don't leave it out because the number of answers is known. It is safe only if both searches are known to go on after q.

## 8. Reproducing this

- `python3 agda/ca28s/check.py`
- `agda/caf2/run.sh roots $(cat agda/ca28s/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 7d2ed620e4f2d8f172b2ced959d7d703ca1903de`
- `CLEAP_AGDA_BASE=7d2ed620e4f2d8f172b2ced959d7d703ca1903de agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda. No proof depends on the Python model.
