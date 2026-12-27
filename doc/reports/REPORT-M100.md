# Report: step M100 (what confirming a whole reply costs, and whether a rule should choose the way)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M100 (PR 928) · base: main with M81A (PR 913), Lean 4.36.0 · module: `Cleap/Bridge/M100Paths.lean` · tests: `Cleap/Tests/M100Tests.lean` · trace: `doc/trace/M100.md` · the protocol and both rules were fixed before the comparison, in `scripts/m100/PROTOCOL.md`

**The choice between the ways to confirm a reply is free, and not worth making. Keep searching for evidence always, as the command does.**

- **Free:** each way confirms the displayed record and no other. That is proved, for any program that chooses.
- **Not worth making:** the search for evidence is 0.6% of the cost. Even the best possible choice, made afterwards with all costs known, saves 0.5% on the client requests.
- **The search is cheap insurance:** one request with eight guards costs 13 times as much without it, and 41 times as much by one equation.
- **What costs is elsewhere:** reading the record is two thirds, the kernel's replay most of the rest. The message costs nothing that counts.

A study: no table and no command changes.

## 1. Which choices are safe

| Way | Read by reduction | What the kernel checks |
| --- | --- | --- |
| `whole` | the whole record | one equation with the whole reply |
| `evidence` (the command's) | the record without the rule left out | the equation without it, and fractions that show there is none |
| `run` | the same | the same equation, and the look at other rules, which it runs itself |

- **One record** (`value_one`, `any_one`): two ways can't confirm two different records. So a rule that chooses can be any program, and can't change a message or a claim.
- **A search is never needed** (`value_run_iff`, `any_run_iff`): `run` confirms each displayed record that names no rule left out.
- **Some searches can't matter** (`idle_same`): where the table has the rule for sums, or there are too many guards or numbers for the look, the check ignores the fractions.

**The three cases of the brief**, in `M100Tests`:

| Case | Result |
| --- | --- |
| A hidden rule that would answer | no evidence confirms any record (`sum_hidden`, `parity_hidden`). Only `whole` is left |
| Another reason that is true | valid, and refused in every way (`other_true`, `other_refused`) |
| No rule left out | `run` and fractions confirm the same record (`open2_run`, `open2_one`) |

## 2. What each part costs

Only 29 of the 216 client requests have a choice. The status of the other 187 is an answer, so no rule left out is looked for.

The command's way, `evidence`, in seconds and as a share of the heartbeats:

| Part | 29 with a choice | | 187 answers | |
| --- | ---: | ---: | ---: | ---: |
| Elaborating the answer | 0.07 | not counted | 0.41 | not counted |
| Reading the record | 42.2 | 67.8% | 36.6 | 67.2% |
| Search: the look for a parity | 0.27 | 0.3% | none | |
| Search: the fractions | 0.21 | 0.3% | none | |
| The statement | 0.05 | 0.1% | 0.33 | 0.7% |
| Replay by the kernel | 36.1 | 28.8% | 31.8 | 31.8% |
| The whole record again (3 requests name a rule) | 3.3 | 2.6% | none | |
| The message | 0.001 | 0.0% | 0.01 | 0.0% |
| **All** | **82.1** | | **68.9** | |

`whole` takes 88.1 s for the 29, and `run` 85.6 s.

Heartbeats count what is allocated, also by the kernel. They repeat to within 0.1%, where times differ by up to a quarter.

## 3. Where the search costs more than it saves

The search costs 40 to 384 thousand heartbeats, 5 to 40 ms. There are three such cases:

| Case | Client requests | The search is wasted because |
| --- | ---: | --- |
| fractions can't matter | 9 | the table has the rule for sums, or the system is too large for the look |
| the guards have no solution, but no sum of two shows it | 7 | there are no fractions, and the kernel runs the look anyway |
| no guard, or one | 7 | the kernel's look is as cheap as the check |

- `run` is cheaper on 23 of the 29, by 8.6% at most. On the other six it is up to 30% dearer: three name a rule left out, and in three fractions replace a longer look.
- `whole` is up to 69% dearer. It runs the look twice, once in `Meta` and once in the kernel.

**The opposite case** grows with the guards. The clients `chain2`, `chain5` and `chain8` ask for a value below the least result:

| Guards, numbers | `evidence` | `run` | `whole` |
| --- | ---: | ---: | ---: |
| 2, 2 | 1,371 | 1,450 | 2,147 |
| 5, 4 | 2,473 | 11,120 | 32,263 |
| 8, 4 | 2,736 | 35,823 | 112,185 |

In thousands of heartbeats. The last row takes 0.37, 6.0 and 14.1 seconds.

## 4. Two rules

- **`skip`**: search as today, but not for fractions that can't matter.
- **`small`**: no search either where there are fewer than two guards.

Cost against `evidence`, in heartbeats:

| Requests | The best choice | `skip` | `small` |
| --- | ---: | --- | --- |
| 29 of clients, from which the rules were made | −0.46% | −0.02%, from −0.5% to +1.6% | −0.12%, from −5.2% to +0.7% |
| 13 held out | −0.07% | −0.06%, from −0.2% to 0 | −0.07%, from −0.2% to 0 |
| 5 made against the rules | −0.36% | +0.24%, from 0 to +0.6% | +3.13%, from +0.2% to **+32.1%** |

In all, and the range over single requests. "The best choice" takes the cheapest of the three ways for each request, with their costs known. All five ways show the same message on all 234 requests.

**Neither is proposed.** The protocol asks for 5% less in all, and at most 3% more on any request.

- **`skip`** gains nothing: finding out that fractions can't matter costs what it saves.
- **`small`** fails on `below`, which has one guard that nothing satisfies. The rule for sums would say so, but it isn't in the table. Without a search nobody foresees this. The kernel refuses, and the whole record follows, for a third more.

**The first obstruction** is this: a cheap rule can't tell a system without solutions from one that has them, and that is what the search finds out.

## 5. What follows

- **Nothing to adopt.** The command's way is within 0.5% of the best choice.
- **A further gain has to come from reading the record or from the kernel's replay.** Both run the search of the reply itself, on the same terms.

## 6. Checks

| What the brief asks | Evidence |
| --- | --- |
| Construction, search, replay and message apart, on the same records | section 2; each way gets the same elaborated answer |
| Where discovery costs more than direct equality | section 3 |
| A hidden rule, another true reason, no rule left out | section 1 |
| An observation-preserving choice, or why it fails | sections 1 and 4: it is safe, and gains nothing |
| No edits to PR 913, no worker processes | the diff |

**Proved:** section 1. **Measured on the requests named:** sections 2 to 4. **Not claimed:** that real users' requests are like these.

**What limits this.** The rules were made from one round over the 29 client requests, so only the other two sets test them. In all 13 held-out requests fractions can't matter, so they test only that case. The five clients of `M100Tests` were made to be hard. The arm `evidence` is step M81's. The command now also skips the search where a system is too large, which is a part of `skip`.

**Command:** `scripts/m100/run.sh DIR`, about an hour. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m100`. The held-out requests ran three at a time, so only their heartbeats count.

**Machine:** a cloud container with 4 processors and 15 GB, doing nothing else during the timed rounds.

**Axioms:** `propext` and `Quot.sound` at most. **Trusted:** Lean's kernel; `Meta`'s reading only for what is proposed.
