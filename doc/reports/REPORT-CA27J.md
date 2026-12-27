# Report: step CA27J (how early two searches can differ)

27 December 2026 · Claude for Timothy Barbour · Brief CA27J in `doc/TASK-AGDA-CA27.md` (PR 1016) · Trace [`doc/trace/CA27J.md`](../trace/CA27J.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27J/`](../../agda/clients/CA27J), [`agda/ca27j/`](../../agda/ca27j), [`agda/test/refused/CA27J/`](../../agda/test/refused/CA27J)

## 1. Answer

CA25K compared two saved places of searches. Here both searches are at their beginning (CA11J's `by-rounds`), and each probe begins there again.

**A difference for one budget only can occur at 2 transitions, and not earlier.** The smallest pair is

| Tree | Its transitions |
| --- | --- |
| `choice [] (ret 7) fail` | none, 7, none |
| `choice [] fail (ret 7)` | none, none, 7 |

The pages for 2 transitions differ. Those for 0, 1, 3 and all more are equal.

**The beginning saves almost nothing in the worst case.** To find the least budget up to q that tells two searches apart, for q ≥ 2:

| Replies | Enough, for each search | Needed in the worst case, for each search |
| --- | --- | --- |
| Without a cost | **q − 1** pages: for 2, 3, ..., q | **q − 1** |
| With the cost | One more than there are answers (CA25K) | n, for n answers within 1 + 2n transitions |

The first row is exact. Without the knowledge that a search is at its beginning CA25K has q + 1 as enough and q as needed.

## 2. What is special about a beginning

Only one thing: the search holds one subtree, its tree. An answer uses one subtree up, and a transition without an answer adds one at the most. So before each transition there must have been no more answers than transitions without one. Together with one exception that is all:

> A word of answers and gaps is the whole of a search from its beginning exactly if it is one letter, or a gap and then at least two letters that two subtrees allow.

Both directions are proved (`Earliest.every-whole`, `Held.whole`), for every tree and every first limit. The exception is that no search is over after exactly two transitions: if the first is a choice, two subtrees are left, and one transition doesn't use up both.

`Fresh.tree-for` makes the tree. A gap is a new choice as long as the rest of the word has room for it. Near the end it is a choice whose key is decided already, or a failure, so that the search is over in time.

## 3. Which requests show a pair

The two searches make one transition, then any p that is allowed, and then the answer v and a gap, or the gap and v. Then the same rest r follows. Let i be the length of p, with the first transition in it, and a the number of answers in p. A request for k answers within w transitions shows the difference exactly in these cases:

| | Quota | Answers wanted | Without a cost | With the cost |
| --- | --- | --- | --- | --- |
| The quota ends between the two | w = i + 1 | k > a | Shown | Shown |
| The answer v is the last one wanted | w ≥ i + 2 | k = a + 1 | Only if r is empty, by the status | Shown |
| All others | | | Hidden | Hidden |

These are `Pair.shown-by`, `hidden-from`, `cost-shown-by` and `cost-hidden-from`. For as many answers as transitions one budget is left, i + 1 (`alone`). The silent cost before the first possible difference is one transition, which is i = 1 for the smallest pair.

**So terminal and nonterminal differ.** If r is empty, a request for the one answer with any larger quota shows the pair by its status. If something follows, only the cost does.

## 4. Why q − 1

**Enough.** The page for 0 transitions is the same for all searches at their beginning. The page for 2 says all that the page for 1 says, because a search that is over within 2 was over after 1. The caller `by-fresh` asks for 2, 3, ..., q, and gives back CA24C's least budget, also when that is 1 (`Pages.fresh-find`, `fresh-few`), for any trees, first limits and stores.

**Needed.** After its first transition the hard search shows just what CA25K's hard snapshot shows, and two subtrees allow that word and each of its variants. A caller of the search is then a caller of the snapshot that asks for one transition less each time (`Needed.shifted`). So CA25K's bound for q − 1 transitions is one for q, counted from the beginning. For each caller with fewer than 2(q − 1) probes there is a search with other notes that it takes for the hard one (`pages-needed-fresh`, `exchange-differs-fresh`). The bound with costs follows in the same way (`answers-needed-fresh`). The first transition is all the setup there is, and it is in the count.

## 5. Checks

- By computing, on all four pairs of stores (`Controls`): the smallest pair, the same with something after it, a leaf against a search that goes on, both callers with their numbers of probes, and a word that needs a decided choice.
- Refused files: a search of two transitions, a caller that begins with the page for 3, and a status that shows the pair although something follows.
- `ca27j/check.py` is a model of its own. It searches 190,282 pairs of a tree with at most 4 choices and a first limit. All words are allowed, and all allowed words up to 5 letters occur. The caller was right 133,210 times. All requests up to 10 answers and 10 transitions to pairs of up to 8 letters show just what the table says.

## 6. Limits

- **The first limit matters for the bound from below.** The hard searches have a first limit that is larger than their word. With first limit 0 the choice at the root waits for a second round. The smallest pair then differs at 3 (`Controls.with-limit-0`). In the model no difference for one budget only was earlier than 3 with that limit. No bound is proved for it.
- With costs a gap of one probe is left, as in CA25K.
- Callers that go on with a session aren't meant here. They need q transitions in all (CA24C's `steps`).
- The bound from below is for the worst case. Few answers allow fewer probes by halving, as CA25K says in its section 6.
- Only probes and transitions are counted. Nothing was compiled or timed.

## 7. Recommendation

1. Don't expect an early difference from beginning again: the worst case has the same size.
2. Ask for the cost. It shows a moved answer with any quota that is large enough, and a page shows it for one budget.
3. A test that compares two searches by one page should not use the largest budget only.

## 8. Reproducing this

- `python3 agda/ca27j/check.py`
- `agda/caf2/run.sh roots $(cat agda/ca27j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`
- `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda. No proof depends on the Python model.
