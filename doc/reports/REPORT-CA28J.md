# Report: step CA28J (fresh searches with a first limit of zero)

27 December 2026 · Claude for Timothy Barbour · Brief CA28J in `doc/TASK-AGDA-CA28.md` (PR 1037) · Trace [`doc/trace/CA28J.md`](../trace/CA28J.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28J/`](../../agda/clients/CA28J), [`agda/ca28j/`](../../agda/ca28j), [`agda/test/refused/CA28J/`](../../agda/test/refused/CA28J)

## 1. Answer

**Three.** Let two of CA11J's searches begin with first limit 0. If their pages differ for one budget only, that budget is 3 or larger. This holds for all trees and on either store, and it is sharp:

| Tree | Its transitions | Page for 3 |
| --- | --- | --- |
| `choice [] (ret 7) fail` | none, none, 7, none | 7 |
| `choice [] fail (ret 7)` | none, none, none, 7 | No answer |

The pages for 0, 1, 2 and for 4 and more are equal.

**Both searches must have first limit 0.** If one has 1 and the other 0, then 2 can be the only budget (`Controls.one-side`).

## 2. The first transitions

| Root | First | Second | Third |
| --- | --- | --- | --- |
| `ret v` | v, and over | | |
| `fail` | None, and over | | |
| `choice i l r` | None: the choice waits for the next round | None: the round begins, with both sides | v if l is `ret v`, and none if not. Never over |

These are `Roots.leaf-notes`, `notes-1`, `notes-2` and `notes-3`. The table says all that a caller can learn within 3 transitions, by CA24C.

**There is a reason behind it, and it says more.** For a choice at the root the search with first limit 0 is the one with first limit 1, one transition later (`Roots.one-later`). So nothing else changes: what holds of first limit 1 holds of 0 with one transition added.

## 3. The proof

- **Two choices.** Their notes for 2 transitions are the same. No caller with a budget of 2 tells them apart, whatever it asks (`Earliest.same-within-2`). So a difference is at 3 or later.
- **A leaf and a choice.** Their pages differ at 1 and at 2 (`leaf-apart`), since one search is over and the other isn't. That is two budgets already.
- **Two leaves.** Their pages are the same from 1 on, so a difference stays for good.

**What quota 3 shows** is exactly the answer on the left (`at-three`): the pages for 3 of two choices differ if and only if one left side is an answer that the other isn't.

## 4. Cost and completion

| Pair and request | Answers | Status | Cost |
| --- | --- | --- | --- |
| `fail` against a choice, quota 1 | The same | **Differs** | The same |
| A leaf against a choice, any answer wanted, quota 2 or more | | | **Differs**: 1 against at least 2 |
| The sharp pair, quota 3 | **Differ** | The same | The same |
| The sharp pair, 1 answer, quota 9 | The same | **Differs** | **Differs**: 3 against 4 |
| The same with something after both, 1 answer, quota 9 | The same | The same | **Differs** |

The first two rows are proved for all choices (`only-completion`, `cost-apart`). The others are examples, on all four pairs of stores. So no one of the three parts of a reply stands for another.

## 5. Checks

- By computing, on all four pairs of stores: the sharp pair, one first limit of 0 only, a leaf against a choice that waits, two choices with the same left side, and the last three rows of the table above.
- Refused files: a page for 2 that shows the answer on the left, and a choice of two failures that is over after one transition.
- `ca28j/check.py` is a model of its own. For all 3,477 trees with at most 3 choices and two names the third transition and `one-later` are as proved. Among all pairs of their 267 words no difference for one budget only is before 3, and a leaf and a choice always differ at 1 and 2.

## 6. Limits

- Only the first difference is bounded. How many probes the worst case needs with first limit 0 is open. By `one-later` it is a question about first limit 1.
- `one-later` is about 0 and 1. For other limits a choice waits in the middle of a round, and nothing like it is claimed.
- Only probes and transitions are counted. Nothing was compiled or timed.

## 7. Recommendation

1. To compare two searches with first limit 0 by pages, begin with the page for 2. It shows whether one of them is a leaf. After that the page for 3 is the first that can show anything.
2. Compare searches with the same first limit. Otherwise a difference may come from the limit and not from the tree.

## 8. Reproducing this

- `python3 agda/ca28j/check.py`
- `agda/caf2/run.sh roots $(cat agda/ca28j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 6e98e1c3dd945540de99df884d82dddcf21c889b`
- `CLEAP_AGDA_BASE=6e98e1c3dd945540de99df884d82dddcf21c889b agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda. No proof depends on the Python model.
