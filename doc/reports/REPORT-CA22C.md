# Report: step CA22C (which checkpoints a limited observer can tell apart)

26 December 2026 · Claude for Timothy Barbour · Brief [CA22C](../TASK-AGDA-CA22.md#ca22c) · Trace [`doc/trace/CA22C.md`](../trace/CA22C.md) · Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8` · Sources [`agda/clients/CA22C/`](../../agda/clients/CA22C), [`agda/test/refused/CA22C/`](../../agda/test/refused/CA22C)

## 1. Answer

**The conjecture holds, and is now proved.** A caller goes on from a stored place and sees only whether the search is over, after requests that cost at most q transitions together. Two places in one search look the same to this caller **exactly if min (transitions left, q + 1) is the same**.

So with at most q left the caller learns the number exactly. With more left it learns nothing but that.

**Requests that stop early at an answer change nothing**, whether the caller pays the quota, the transitions made, or anything in between. Nor does it help to choose each request after seeing the statuses so far.

**One list of requests sees everything there is to see:** a look with quota 0, and then one transition at a time, q times. A single request for all q transitions sees less, only whether at most q are left.

CA20J's contract for exact continuation is unchanged. Places that this caller can't tell apart do give different answers later.

## 2. The caller

| Part | In `CA22C.Observing` |
| --- | --- |
| Requests fixed beforehand, and the status after each | `statuses` |
| Requests that depend on the statuses so far | `Plan`, `watched` |
| What a request costs | A parameter, at least the transitions made and at most the quota (`Fair`). `by-quota` and `by-work` are the two ends |
| The budget | No request gets a larger quota than what is left of it |

The caller sees no answer, no number of answers and no cost. Both other callers in section 4 see more than this one.

## 3. What is proved

For every finite tree, first limit, two histories `rs` and `rs′` from the start of that search, and q. `still-left` is what the whole search has beyond the transitions spent (`left-is`).

| Statement | Name in `CA22C.Criterion` |
| --- | --- |
| Same min: every plan shows the same, for every fair charge | `alike` |
| `steps q` shows the same: same min, for every fair charge | `told-apart` |
| The same two, for lists of requests with quotas of at most q together | `alike-lists`, `told-by-lists` |
| A single request for q answers within q shows only whether more than q are left | `single` |
| With more than q left every status is `cut`, whatever is asked | `blind` |
| `steps q` counts down what is left | `steps-show` |

**Why early stops don't matter.** With more than q left on both sides, no request can reach the end, so each status is `cut`. With the same number left, at most q, both places are the same session (`same-place`), and then early stops are the same too. The second half needs both places to be in one search from one start.

An independent trial came first: the script `ca22.py`, written when the packages were prepared, looks for a list of requests that separates two places. It found the criterion right in all 46,416 cases, for both charges. That was a finite test, with at most 8 transitions and q up to 3. The proof has no such limits.

## 4. Smallest separating cases

`deep` has 9 transitions, with answers after 3 and 8. The last transition is a failure.

| Case | Name in `CA22C.Controls` | What it shows |
| --- | --- | --- |
| q = 0, a final failure | `nothing-allowed` | After 8 all answers are given and one failure is left. The status alone tells 8 from 9 |
| A gap | `in-a-gap`, `gap-too-long` | 4 and 5 are between the answers. Four transitions tell them apart, three don't |
| One request against steps | `one-request`, `step-by-step` | With q = 2 one request shows `exhausted` from 7 and from 8, and the steps tell them apart |
| An early success | `stops-early`, `what-is-paid` | A request for one answer within 7 stops after 1 transition and shows `cut`, though 7 would end the search |
| A caller who sees answers | `with-answers`, `last-answer` | One transition tells 0 from 2. The statuses need 7 |
| Two different searches with 3 left each | `two-searches` | One request tells them apart, so the criterion is only for places in one search |

**Three faulty variants:** the criterion with q in place of q + 1 (`one-less`), a budget that charges nothing (`for-nothing`), and a caller who hears what each request cost (`told-the-cost`). Each gives another result than the criterion. **Three refused files, each with an accepted twin:** `OneLess`, `OneRequest`, `WithAnswers`.

## 5. What follows

- **For tests of checkpoints.** A test that only looks at whether the search is over, and spends at most q, can't notice a wrong number while more than q transitions are left on both sides. It has to look at the answers as well, or go to the end.
- **For storing less.** A client that needs only such statuses could keep min (left, q + 1) instead of the number. It couldn't go on with it: the answers so far and the later ones need CA20J's number.
- **For larger q.** The criterion becomes CA20J's `same-spent` once q is as large as the search: then only equal numbers are alike.

## 6. Limits

- The runtime's list as store, steps of one, finite trees. CA20K moves sessions to the other store with the same statuses.
- No exact criterion is given for a caller who sees answers. It tells at least as much as the statuses do, and the cases above show that it tells more.
- All of this is about proofs and closed cases. No program was compiled and nothing was timed.

## 7. Recommendation

1. Keep the exact restoration contract of CA20J as it is.
2. Compare answers and statuses in tests of checkpoints, with small steps. Statuses after one large request are the weakest test.
3. Don't show the cost of a request to a caller who should not learn where the search is. It tells more than the status.

No decision is needed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca22c/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8`
- `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request. Trusted is Agda with its machine arithmetic.
