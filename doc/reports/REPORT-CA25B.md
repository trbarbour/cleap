# Report: step CA25B (two kinds of evidence on one report)

26 December 2026 · Claude for Timothy Barbour · Brief [CA25B](https://github.com/trbarbour/cleap/pull/927) · Builds on [CA20F](REPORT-CA20F.md) and [CA23Q](REPORT-CA23Q.md) · Trace [`doc/trace/CA25B.md`](../trace/CA25B.md) · Base `a5558f9c` · Sources [`agda/clients/CA25B/`](../../agda/clients/CA25B), [`agda/test/refused/CA25B/`](../../agda/test/refused/CA25B)

## 1. Answer

**The sum's keys as evidence never tell less than the keys of all draws, if the report is the same.** This is proved for every report, whatever its solver knew. For the landed users of CA20F and CA23Q it holds for every query, budget and fuel, with any choice of CA23Q's indexes, and also for its verdict alone.

Of the two verdicts on one report, one of three things is true (`Right._⊑_`):

| All draws | The sum's keys | Name |
| --- | --- | --- |
| A status | The same status | `same-status` |
| Unknown | A status | `now-known` |
| Unknown, too little fuel | Unknown, for the same reason | `same-reason` |

**So with the shorter solver the sum's keys are the better evidence**, and there is no reason to count all draws. That they are right is CA20F's theorem. It isn't used here, and this step says nothing about it.

This doesn't compare CA20F with CA19F, whose solver has another list of keys and so makes another report. That is CA25A's question.

It is a study in the verified core. Nothing that landed is changed.

## 2. Why

A skipped subtree is covered if the keys that are still open there are at most the fuel that is left.

1. **Each key of the sum is a key of some draw** (`sum-within`).
2. **Each of the two lists has a key once.** That is so because both go through CA19F's `distinct`.
3. **So at every place at most as many of the sum's keys are open** (`fewer-open`), and what is covered by all draws is covered by the sum's.

**Decided keys.** The proof goes along the shorter list. A key that is decided counts in neither price. A key that is open is decided for the rest of the argument, which takes exactly one off each price. So the argument needs no order and no position in the lists, and it holds for any decisions, not only for those that a search makes.

**Repeated keys.** Being contained isn't enough. In CA19F's `weighed-in` the sum meets 28 keys, of which 4 are different, and all draws have the same 4. With fuel 4, all draws say exhausted. The sum's keys as they are met would say unknown (`as-met-is-worse`). Point 2 is what excludes this.

## 3. Examples

All with budget 99, one report for each line.

| Query; fuel | All draws | The sum's keys | Name |
| --- | --- | --- | --- |
| `wider 9 3 4 2`; 6 | unknown | **exhausted** | `improves` |
| `wider 3 1 2 1`; 3, where keys are decided before the skips | unknown | **exhausted** | `decided-keys` |
| `wider 9 3 4 2`; 5 | unknown | unknown, same reason | `both-unknown` |
| `wider 9 3 4 2`; 9 | exhausted | exhausted | `both-know` |
| `carried 2 3 2 1`; 3 | **cut** | **cut** | `still-cut` |
| `carried 9 3 2 0`; 2 | unknown | exhausted | `not-reached` |

In the second line the three skipped subtrees have fuel 2, 0 and 1. All draws have 3, 1 and 2 open keys there, and the sum has 2, 0 and 1 (`decided-by`).

**A draw for the answer only.** `carried` reads `w` behind the guard. Where the guard is reached and `w` has no fuel, the walk itself finds the cut. Both kinds of evidence then say cut, though the sum's own keys have fuel. Where the guard isn't reached, `w` costs nothing, and only the sum's keys show it.

**The reason** changes only against no evidence at all, which says "no evidence" (`no-evidence-at-all`).

## 4. What is proved

| Statement | Name |
| --- | --- |
| Two lists with each key once, the one within the other: fewer open keys after any decisions | `Right.fewer-open` |
| Then the verdict of any report is as good or better | `Right.judged-better` |
| The sum's keys are among those of all draws, for every point | `Right.sum-within` |
| **For every point and every report, the sum's keys are as good or better** | `Right.sum's-better` |
| For CA20F's `ask-quick` | `Right.better` |
| For CA23Q's `ask-quick-one` and `verdict-alone`, for any two choices of the indexes | `Right.better-one`, `better-alone` |
| A known status stays; an unknown reason was there before | `Right.keeps-status`, `keeps-reason` |

`fewer-open` and `judged-better` are about any two lists. So they serve for other evidence too, such as a list that lies between the two.

## 5. What was checked

- **Two refused files**, each with an accepted twin. `OtherWay` claims the comparison in the other direction. `RepeatedKey` uses it for a list that has a key twice.
- **No program was compiled.** The theorem covers every report. How often the sum's keys know more was counted by CA20F: 3,249 against 2,871 of 3,546 queries for `wider`, 3,311 against 3,153 for `carried`, and 817 for both in `weighed-in` ([its report, section 5](REPORT-CA20F.md)). These fit the theorem.

## 6. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum, then a pair of sums.
- **One report.** Two solvers with different keys can skip different subtrees.
- **Nothing about time.** Counting fewer keys is less work, but the lists have to be found first.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca25b/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
