# Report: step CA23C (what a caller learns who also sees the answers)

26 December 2026 · Claude for Timothy Barbour · Brief [CA23C](../TASK-AGDA-CA23.md#ca23c) · Trace [`doc/trace/CA23C.md`](../trace/CA23C.md) · Base `ebae456899639f7dd39a180768dd92b1036548c9` · Sources [`agda/clients/CA23C/`](../../agda/clients/CA23C), [`agda/test/refused/CA23C/`](../../agda/test/refused/CA23C)

## 1. Answer

**The conjecture holds, and is now proved.** Take the *notes* of the next q transitions: whether the search is over, and then for each transition the answer that it gives, or that it gives none, and whether the search is over after it. Two sessions show the same to every caller who may spend q transitions **exactly if these notes are the same**.

**Nothing else helps the caller.** This holds if the caller pays quotas, or the transitions made, or anything between. It holds if each request depends on all replies so far. And it holds if the caller is told what each request cost, because the notes contain that already.

**The two sessions needn't belong to one search.** Any two sessions with answers of one type are covered. For a caller who sees statuses only, CA22C had to assume one search.

**The first difference can be found.** If answers can be compared, a function gives the least budget that shows a difference, and the requests that show it: a look, and then one transition at a time.

## 2. What is proved

For every q and every two sessions of the list search, whatever requests came before.

| Statement | Name in `CA23C.Exact` |
| --- | --- |
| A request within quota w ≤ n is answered from the notes of n transitions: the answers, the cost, and the notes of what is left | `read-is` |
| So all replies are, for each plan and each fair charge | `from-notes`; for lists `replies-are` |
| The same notes: no caller sees a difference | `alike`, `alike-lists` |
| The notes are computed from the replies to `steps q` | `noted-is` |
| So the same replies to that one list give the same notes | `told-apart` |
| No difference within q, or the least budget with one | `search-difference` |
| Notes that agree for every q belong to one number of CA20J, within one search | `same-number` |

**How early satisfaction is handled.** A request that wants one answer stops at it. `read` does the same on the notes, and what it leaves is again notes of the session after it. So early stops need no case of their own.

## 3. A reader who knows where answers come from

All of this holds for answers of any type. So give each answer the path to it in the tree (`CA23C.Origins.labelled`). A reader who learns origins learns exactly the notes of the labelled search.

**The labelled search is the plain one:** at every place, its notes without the paths are the plain notes (`plain-notes-after`). So such a reader learns at least as much. It can be more: `sevens` has the answer 7 three times. After 1 and after 3 transitions the next transition gives a 7 and more is to come. For the values these places are alike with q = 1. The paths differ (`same-value`, `other-origin`).

The path stands for the origin here. The link to the source certificates of CA11J isn't made.

## 4. Smallest separating cases

`deep` has 9 transitions, with the answers 2 and 1 after 3 and 8.

| Case | Name in `CA23C.Controls` | What it shows |
| --- | --- | --- |
| As much left, other answers | `other-answer`, `shown-by` | 5 or 6, after two transitions: the least budget is 2. The statuses never differ |
| A failure after the last answer | `last-failure` | A look with quota 0 shows it |
| Zero demand | `nothing-wanted` | It costs nothing and shows the status |
| Early satisfaction | `satisfied-early` | One answer within 7 costs 1, and leaves the notes from the next place |
| Repeated values | `same-value`, `two-steps` | Alike with 1 transition, told apart with 2 |

**Two faulty kinds of notes.** Without the times, the places 0 and 1 have the same answers within 3, and a caller tells them apart with 2 (`without-times`). Without the end, 8 and 9 look the same for q = 0 (`without-end`). **Three refused files, each with an accepted twin:** `WithoutTimes`, `WithoutEnd`, `ValuesOnly`.

An independent trial came first (`small.py`, written when the packages were prepared): 364 searches of up to five transitions with two different answers, q up to 3, and up to three requests. The classes by notes and by replies were the same. That was a finite test. The proof has no such limits.

## 5. What follows

- **For tests.** To compare two sessions up to q transitions, `steps q` is enough. No other requests, and no random ones, can find more. The cost is one request for each transition.
- **For clients.** Hiding the cost of a request from a caller who sees answers hides nothing.
- **For the checkpoint of CA20J.** Nothing changes. Within one search the notes for every q determine the number, and the number the session.

## 6. Limits

- The runtime's list as store, and steps of one.
- The notes are a way to state the result. They are no proposal for an interface: they contain an entry for every silent transition.
- No program was compiled and nothing was timed.

## 7. Recommendation

1. Use `steps q` when two searches or two stores have to be compared exactly.
2. State results about pages with the notes: a property of the notes holds for every way to ask.

No decision is needed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca23c/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9`
- `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request. Trusted is Agda with its machine arithmetic.
