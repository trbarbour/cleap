# Report: step M67 (evidence that a list of rules failed)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M67 (PR 726) · base: main cf83846a, Lean 4.36.0 · module: `Cleap/Bridge/M67Miss.lean` · tests: `Cleap/Tests/M67Tests.lean` · measurement: `scripts/m67`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M67.md`

**In short:** two short pieces of evidence replace two searches. Whole numbers that satisfy the guards show that no sum of the guards refutes them, and one open case shows that the search by cases found no tree. The kernel then checks the whole list of failures in 160 s instead of 427 s on 29 generated requests, and in 16 s instead of 26 s on 105 client requests. All 761 wrong lists were refused. One request took 3 s longer, so my rule for a proposal isn't met. A simpler change saves part of it without any evidence, and I suggest that one (section 6).

## 1. The smallest evidence for two rules

A reply "no certificate found" says that each rule of the table was tried and gave nothing. Today the kernel confirms that by trying all of them again. The two rules that cost most have better evidence:

| Rule | What it looks for | Evidence that it fails |
| --- | --- | --- |
| `freeN` | multipliers whose sum of the guards is a contradiction | **fractions that satisfy all guards**, as whole numbers over one divisor |
| `guardsClash` | a complete tree of cases that refutes the guards | **the way to one case that stays open**, as a list of places |

**Why fractions are enough.** Each guard holds at them, so every admitted sum holds at them too, and a sum that holds is no contradiction (`dual_refutes`). By the theory of linear inequalities such fractions exist exactly where no multipliers do. So the evidence is missing only where the rule would have succeeded with a better finder.

**Why one open case is enough.** In a search that ends with a complete tree, every case that can be reached is closed, and none is deeper than the budget of 100 (`refuted_follow`). So one open case, or one way of 100 steps, shows that the search has no tree, however many cases there are beside it.

**Smaller evidence isn't possible in general, but none is needed sometimes.** For `guardsClash` the empty way does where the first case is open already.

## 2. What is proved

| Claim | Theorem |
| --- | --- |
| **The miss itself**: the checker of `#logic_neg_table` returns nothing for this table and this request | `absent_none`, `check_none` for one value |
| What is displayed then, up to the function that says how exact the searches are | `absent_status` |
| No multipliers at all | `dual_refutes` |
| No tree of cases | `openAt_refute` |

`allFail` takes one entry for each rule, in the table's order. An entry for another rule doesn't pass. These lists are refused, in the tests and on every request of section 5:

- an entry left out, one entry twice, no entries;
- the entries of the two rules exchanged;
- evidence for another request;
- a way that ends after 99 cases, where the search would go on;
- a way that leads nowhere, and the divisor zero.

**A miss is no exclusion**, and the tests have both kinds:

- `odd` asks for `2z = 2y + 2x + 1`. Both rules fail, with evidence, and there is no result all the same (`odd_excl`): the rule about even and odd sums finds that, if the table has it.
- `half` asks for `2x = 1`. The fraction 1/2 shows that `freeN` fails. `guardsClash` succeeds, so no list passes for the two together (`half_none`).

**Nothing changes in a table.** The evidence is about the search as it is. No rule, table or command reads this module.

## 3. What the evidence says of the displayed reason

| Displayed | Known from the evidence? |
| --- | --- |
| No certificate found, or no rule applies | the miss is. Which of the two comes from `absentExact`, which runs a search again |
| The reason of the search by cases: its budget is spent, or a case that can't be split | **yes, if the way goes through first cases only**, up to one possibility: the trials that follow may have found numbers (`reason_first`, `reason_spent`) |
| How many cases are left open | no. That needs the whole search |
| Another explanation, the rule left out | no |

For `gap` of step M12 the way of a hundred first cases determines the reason "the first 100 ways gave no answer". The number 1,801 beside it isn't determined.

## 4. What is still a replay

- **Every other rule** is run again (`run`). So is `freeN` where no fractions exist: there multipliers do exist, and the finder of today's command, which tries pairs, misses them. That is a miss of the finder and not of the rule.
- **Inside `guardsClash`** two short searches run again: raising the unknowns from zero, and looking for a cycle.
- **The way is walked** step by step. A way of 100 cases costs 100 steps of the search.
- **The displayed reason**, see section 3.

**A simpler gain on the way.** After its search by cases, `guardsClash` tries four times 200 steps to find numbers. For a tree this never matters (`searchLast_refuted`, step M12). Leaving the trials out returns the same tree or none (`refuteOnly_eq`). The entry `search` in a list is that shorter search. It needs no evidence.

## 5. Cost

The kernel's time for the claim "the table returns nothing for this request", by a replay and by evidence:

| Requests | Replay | Evidence | Ratio | Median | Slowest | Slower by over 100 ms |
| --- | ---: | ---: | ---: | --- | --- | ---: |
| 105 of the client requests | 26.1 s | 16.3 s | 0.63 | 55 to 47 ms | 4.2 to 4.1 s | 0 |
| 29 generated systems | 427.1 s | 159.6 s | 0.37 | 10.0 to 0.33 s | 67.8 to 37.1 s | 1 |

One rule at a time, where evidence was found:

| Rule | Requests | Replay | Evidence | Without the trials (`search`) |
| --- | --- | ---: | ---: | ---: |
| `freeN` | client, 14 | 4.39 s | 0.30 s | |
| | generated, 20 | 215.2 s | 1.0 s | |
| `guardsClash` | client, 54 | 11.5 s | 6.0 s | 6.3 s |
| | generated, 29 | 67.6 s | 5.9 s | 8.0 s |

- **Size:** the evidence of a whole list has 27 nodes at the median for the client requests and 443 for the generated ones. The largest has 1,843. A replay has none: its proof is one equation by computation.
- **What is left** in the generated requests is nearly all `freeN`, run again where multipliers exist and its finder misses them. That takes up to 37 s for one request.
- **The slower request** is `wide:80`. There `freeN` has to run again and takes 27 of the 28 s, so evidence can't help. I timed it four more times (`again.txt`). In all six pairs the evidence was slower, by 0.2 to 4.1 s, with 1.6 s as the median. The replay itself varies by 3 s. I don't know the cause: the rules timed one by one show no such difference.
- **Not the whole reply.** A displayed reply also says how exact the search was and why it stopped. That runs the search by cases again (`settled`, `shareOf`), and no evidence here replaces it.

## 6. What I suggest

My rule, fixed before the measurement: a proposal if the claim takes at most half the time on one of the two sets, **and** no request loses more than 100 ms. The generated requests pass the first part with 0.37 and the client requests don't. One request, `wide:80`, fails the second part. So the rule isn't met, and I don't propose the evidence as it stands.

**P1, for Tim: leave the trials out of `refute?`.** *Adopted:* Tim approved it on 26 December 2026, and step M82 applied the patch and measured it (`REPORT-M82.md`). The patch is `scripts/m67/shorter.patch`. It changes one expression of the definition in `M9Cases` and four proofs that unfold it.
- It returns the same tree or none for every input (`refuteOnly_eq`), so no message changes, and it needs no evidence.
- From the times of the parts I estimate 20% less for the kernel's claim on the client requests and 14% on the generated ones. The patched project itself wasn't timed.
- I applied it to a copy of the whole project. The full build and all tests pass.
- It isn't in this pull request, since the rule belongs to the public table.

**P2, not yet: evidence for `freeN` in a command.** The gain is large, but only for wide systems without small multipliers. It needs a finder that runs outside the kernel (steps M47, M65), and a displayed reply would keep its other searches.

## 7. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| The smallest data for a finite list of eligible rules on one request | section 1; `Failure`, `allFail` |
| Two nontrivial rule families | `freeN` and `guardsClash` |
| The exact miss, and what is determined of the reason | sections 2 and 3 |
| The remaining replay, explicitly | section 4; `Failure.run`, `Failure.search` |
| Refuse skipped rules, duplicates, other requests, an early cutoff | section 2; `M67Tests`; `controls.txt` |
| Proof size and kernel cost against a replay | section 5 |
| No exclusion from a miss, no change of a table | section 2 |

**Commands:** `scripts/m67/run.sh DIR`, about 45 minutes. **Raw data:** `raw.txt`, `controls.txt`, `again.txt` and `summary.txt` in `scripts/m67`.

**Not measured:** the time to find the evidence. It runs in Lean's interpreter in this harness, outside the kernel. A command would need it by reduction in `Meta` or as a program, and that is a question of its own (step M47).

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, with nothing else running while times were taken, except an editor.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M67Tests` and required of each theorem of the measurement.

**Trusted:** Lean's kernel for every theorem. Not trusted: the finder of the evidence.
