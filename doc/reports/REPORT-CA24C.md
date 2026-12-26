# Report: step CA24C (two sessions compared across the stores)

26 December 2026 · Claude for Timothy Barbour · Brief CA24C in `doc/TASK-AGDA-CA24.md` (PR 866) · Trace [`doc/trace/CA24C.md`](../trace/CA24C.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24C/`](../../agda/clients/CA24C), [`agda/test/refused/CA24C/`](../../agda/test/refused/CA24C)

## 1. Answer

**CA23C's criterion holds across the stores.** Take one session on the list and one on compressed paths, from any two searches with answers of one type. A caller who may spend q transitions sees a difference exactly if their notes of the next q transitions differ. How the caller asks, decides or pays makes no difference.

**No store invariant is needed.** The proof needs that a trie answers each lookup as *some* list of decisions does. Every trie does, also one that no search made. So the result isn't limited to reachable sessions.

**One request is enough.** If b is the least budget that shows a difference, then the page of b answers within b transitions shows it. With less than b, no number of requests does. So the budget and the number of pages are two different things: the budget has to reach b, and one page is all it takes.

## 2. What is proved

For all sessions x of a store h and y of a store h′, the same or the other (`CA24C.Exact`):

| Statement | Name |
| --- | --- |
| The same notes for q: no caller sees a difference within q, also one that decides as it goes and is told each cost | `no-difference`; for lists `no-difference-lists` |
| The same replies to one list, a look and then q single transitions: the same notes | `told-apart` |
| No difference within q, or the least budget with one. A single page shows it, and nothing does with less | `search-difference`, `First-difference` |
| Two histories of one search, each on its own store, lead to sessions alike for every q exactly if they made as many transitions | `same-place`, `same-number` |
| Each trie looks up as a list does, and each session has one of the list beside it | `Twins.listed`, `twin-alike` |

The costs are those that CA11J's counted request reports on the store itself. `search-difference` computes, and needs that answers can be compared.

**The page is new for one store as well.** CA23C gave a list of b + 1 requests. While b isn't known, that list is still needed: a page for more than b transitions can hide the difference, since an answer that comes a little later is then on both pages.

## 3. Which invariant, precisely

There are two questions.

- **Can two sessions be compared by their notes?** Always.
- **Is a session at the same place as another of the list?** That needs CA11J's `Alike`: the same prices, keys and subtrees in order, and stores that agree on *every* key. Requests keep it.

`Controls.lost-decision` separates them. The trie of `lost` has forgotten a decision. The theorem holds of it, and a budget of 2 tells it from the session with the decision.

## 4. Controls

Each by computing, most with one session on each store (`Controls`):

| Case | Name | What it shows |
| --- | --- | --- |
| The same place, reached in different ways | `same-notes`, `one-place` | No difference within 9, which is all |
| Another answer | `other-answer` | Least budget 2 |
| Silent transitions | `silent-steps` | An answer one transition later: least budget 2, and nothing with 1 |
| The end | `end-at-zero` | Quota 0 shows it |
| Idle requests | `idle`, `looking-on` | Nothing wanted costs nothing. Five looks show no more than one |
| Equal answers, other origins | `same-value`, `other-origin` | Alike by value, and not with the path beside each answer |
| **Faulty schedule:** a page for one answer | `stops-early` | It stops at its answer, and shows nothing although the budget is enough |

Three refused files, each with an accepted twin: `WholePage`, `LostDecision`, `ValuesOnly`.

## 5. What follows

- **To test one store against the other** up to q transitions, `steps q` is enough. To confirm a known difference at b, one page is.
- **Results about pages of the list** that are stated with notes hold for compressed paths too, without another proof.

## 6. Limits

- Rounds with steps of one, and the two stores of CA11J. A third store would need its own `listed`.
- The notes are a way to state the result, and no proposal for an interface.
- No program was compiled and nothing was timed. The brief asks for proofs and a schedule only.

No decision is needed.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca24c/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`
- `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda with its machine arithmetic.
