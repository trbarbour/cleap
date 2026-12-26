# Report: step CA20F (the keys that a guard needs, and other evidence for the status)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20F](../TASK-AGDA-CA20.md#ca20f) · Builds on [CA19F](REPORT-CA19F.md) · Trace [`doc/trace/CA20F.md`](../trace/CA20F.md) · Base `790d90cb`, with CA15E as it was before CA20H · Sources [`agda/clients/CA20F/`](../../agda/clients/CA20F), [`agda/test/refused/CA20F/`](../../agda/test/refused/CA20F), [`agda/ca20f/`](../../agda/ca20f)

## 1. Answer

**The solver needs only the keys that the guard's sum reads.** In CA19F it got the keys of every number that the query draws. With the smaller list the answers are the same, in the same order, at every fuel and budget, and the solver is told every bit that it was told before. Nothing has to be proved for a new query: the list is computed from CA19F's checked package.

**The status has evidence of its own.** The user names it, and settling gives the reference's outcome with each kind:

| Evidence | What it counts for each skipped subtree | If that isn't enough |
| --- | --- | --- |
| `none` | Nothing | Unknown: no evidence |
| `all-draws` | The open keys of every number that the query draws | Unknown: too little fuel |
| `the-sum's` | The open keys of the sum alone | Unknown: too little fuel |

**The rule "a bit that the sum doesn't use costs nothing" is wrong for a search.** A query can read such a bit behind the guard, for its answer. `carried` does: the three keys of its sum have fuel, and the reference is cut all the same. The false rule gave a wrong status for 348 of 3,546 such queries.

**But it is right for the subtrees that the search skips, and this is new.** A subtree is skipped because the sum can't be paid there. So the reference never gets behind the guard in it, and never opens a bit that only the answer reads. This is proved for every program (`Behind`, `Right.skipped-lost`). The part that is walked needs no rule, because the walk itself notices when it is cut. That makes the third kind of evidence sound. It goes beyond the brief, which asked for the first two.

It is a study in the verified core. The runtime, the generator and CA19F are unchanged. Work was counted and not timed.

## 2. The smallest examples

`wider t u b c` draws `x`, `w` and `y`, and pays `t = x + 2y`. Nothing uses `w`. `carried` is the same query with the answer `(x , w)`. `x` is at most `b`, `w` at most `u`, `y` at most `c`.

| Query; fuel | The reference | Fuel for the sum's keys? | Verdict by all draws | Verdict by the sum's keys |
| --- | --- | --- | --- | --- |
| `wider 4 3 4 2`; 6 | exhausted | 6, yes | **unknown** | exhausted |
| `carried 2 3 2 1`; 3 | **cut**, in the part that is walked | 3, yes | cut | cut |
| `carried 9 3 2 0`; 2 | exhausted, all of it skipped | 2, yes | unknown | exhausted |

The second line refutes the rule for a whole search. The third shows a bit that the answer would read, and that costs nothing because no answer is reached.

`weighed-in b t` computes `y` from `x`, so `y` repeats the keys of `x`. For `b = 4` the sum meets 28 keys, and 4 of them are different. Counting a key each time it is met would be sound evidence, and would ask for fuel 28 where 4 is enough (`each-time`).

## 3. What is proved

For every program in CA19F's syntax, every offer, supply and environment, all fuels and all budgets:

| Statement | Name |
| --- | --- |
| The list has every key of every number in the sum | `Enough.support-reads` |
| **The solver is told each computed bit, with its key and in order**, wherever in the sum the hint is | `Enough.support-tells`; for the keys of all draws `all-tell` |
| **The same answers, in order and with repetitions** | `Right.answers-right` |
| **A verdict that names a status names the reference's**, by each kind of evidence | `Right.verdict-right` |
| **Settled, the whole outcome**, by each kind of evidence | `Right.outcome-right` |
| Any list that covers a tree prices it. The list has nothing to do with the solver's unknowns | `Right.covered-ends` |
| **In a skipped subtree no path pays the sum**, whatever is behind the guard | `Right.skipped-lost` |
| So fuel for the open keys of the sum is enough there | `Behind.lost-ends` |

**What was free, and what wasn't.** That the hints stay sound was already in CA18B: its theorem holds for any list, because a bit with an unknown key is dropped. The answers follow at once. What needed proof is that nothing is dropped, and the whole of the status.

**Both equations** of the three packages are checked again, by `refl`: `terms` and `trees`. Where CA19F offers no package the search is the ordinary one, the status is known, and the reason is that of the offer (`reasons`, `ordinary-known`).

## 4. Without a key that is used

With the first of the sum's keys left out:

- **A bit is lost.** Agda refuses `ForgottenKey`.
- **The search visits more.** `wider 8 0 4 2` has 9 nodes instead of 6. The answers stay right.
- **As evidence it is wrong.** `wider 9 0 4 2` at fuel 5 is said to be exhausted and is cut. The same happens for the repeated key of `weighed-in`.

In the comparison below this fault gives a wrong status for 57, 57 and 16 queries, and the runner fails if it finds none.

## 5. Counts

GHC's counters (`-fhpc`), as in CA19H, with a process for each request. Budget 1,000,000. "To keep each once" is the number of comparisons of two keys that finding the repeated ones takes.

| Query `t u b c`; fuel | Keys met: sum, all draws | Keys kept | To keep each once | Nodes | Constraints |
| --- | ---: | ---: | ---: | ---: | ---: |
| `wider 40 20 40 20`; 60 | 60, 80 | 60, 80 | 1,770, 3,160 | 1,191, 1,191 | 1,040, 1,040 |
| `wider 40 200 40 20`; 60 | 60, 260 | 60, 260 | 1,770, 33,670 | 1,191, 1,191 | 1,040, 1,040 |
| `carried 40 20 40 20`; 80 | 60, 80 | 60, 80 | 1,770, 3,160 | 1,801, 1,801 | **1,040, 1,880** |
| `weighed-in`, `b` 40, `t` 83; 40 | 1,720, 1,720 | 40, 40 | 35,220, 35,220 | 985, 985 | 324, 324 |

- **An unused draw no longer matters.** Its size changes nothing with the sum's keys.
- **The nodes are the same, as they must be.** The constraints are fewer where the search opens a bit behind the guard, because the solver isn't told of it.
- **Repeated keys gain nothing here.** `weighed-in` reads all its draws. Finding its 40 different keys takes 35,220 comparisons, for a search of 985 nodes. An index would remove most of that, as CA19G did for the payment.
- **CA19F computes its list of keys twice**, by the counts: for `weighed-in` at `t` 164, where the search stops at once, it compares exactly twice as many bits of keys as this step does with the same list (1,974,640 and 987,320). Here the list is an argument. `recorded.txt` has the comparisons of bits for whole requests. The difference there between the two versions comes from both causes.

**The status.** Settling an unknown status walks the reference in the skipped subtrees:

| Query; fuel | By the sum's keys | By all draws, and CA19F |
| --- | --- | --- |
| `wider 40 20 40 20`; 60 | exhausted, no walk | unknown, 10,630 nodes |
| `wider 81 20 40 20`; 60 | exhausted, no walk | unknown, 11,151 nodes |
| `carried 81 20 40 20`; 60 | exhausted, no walk | unknown, 11,151 nodes |
| `carried 40 20 40 20`; 80 | exhausted, no walk | exhausted, no walk |

How often the status is known without a second search, over the grid of the comparison:

| Query | Asked | No evidence | All draws | The sum's keys |
| --- | ---: | ---: | ---: | ---: |
| `wider` | 3,546 | 2,115 | 2,871 | 3,249 |
| `carried` | 3,546 | 2,397 | 3,153 | 3,311 |
| `weighed-in` | 900 | 599 | 817 | 817 |

## 6. What was checked

- **Outputs before counts.** 7,992 queries, 271,728 requests: answers, verdicts, settled outcomes, nodes, constraints and lengths of the key lists, for the three kinds of evidence and for CA19F. All agree with CA18B's account in Python, which has its own search and solver. The three queries are written in the runner once more.
- **Two wrong rules** run in the same program, and the runner checks that each is caught.
- **Three refused files**, each with an accepted twin: `ForgottenKey`, `UnusedIsFree`, `UncoveredDraw`.

## 7. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum, then a pair of sums.
- **The third kind of evidence rests on that shape.** If something is read between the draws and the sum, or a tree is skipped for a reason other than the sum, its theorem says nothing.
- **Not every status becomes known.** With less fuel than the sum has open keys, the reference may still end. CA13D's rule would decide more for the payment.
- **CA15E is the version before CA20H.** The answers, verdicts, nodes, constraints and key counts don't depend on it. Each request for them asks for one field. The settled outcomes walk the pruned search more than once in this version. That isn't in the tables.
- **No times.**

## 8. Recommendation

1. **When CA19F is next revised, give the solver the sum's keys only.** It is never more work for the solver, and needs no new proof for a query.
2. **Use the sum's keys as evidence for the status too, with `Behind`'s theorem.** Never use them without it: the count alone looks the same as the wrong rule.
3. **Compute the list once**, and find repeated keys with an index if draws depend on each other.

These are inputs for the next design round. Nothing is adopted here, and no decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20f/run.py check'`, about four minutes.
- `agda/caf2/run.sh roots $(cat agda/ca20f/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base 790d90cb`: passed.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
