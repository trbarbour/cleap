# Report: step M59 (failed searches for an order are remembered)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M59 · base: main 7377f536, Lean 4.36.0 · experiment: `Cleap/Bridge/M59Memo.lean` · tests: `M59Tests.lean` · measurement: `scripts/m59` · trace: `doc/trace/M59.md`

**Step M43's search for an order can remember what failed, and its answers stay the same. It pays only where the search is long, in systems of 8 or 9 unknowns. There it settles all 100 requests in a fifth of the time.**

- **A failure is remembered together with its proof.** So a stop at a limit can't be remembered by mistake, and a wrong memory can't give a wrong answer.
- **The answers are step M43's**, wherever that search comes to one, with no more links (`find_same`).
- **The rows must be compared without regard to their order.** Compared one by one, 77,545 links are needed on the large set. In any order it is 18,942, and without a memory 238,619.
- **With up to 6 unknowns it doesn't pay.** The search takes 1% to 23% more time there.

**Recommendation:** use the memory with `anyOrder` for 8 or more unknowns, or after a search without it has used some hundred links. Leave it out for smaller requests. No rule, table, finder or default is changed by this step.

## 1. What is remembered, and what is compared

Step M43 tries each hidden unknown that can go, and searches the rest. When all fail, that part of the search is a dead end. Another order of the same unknowns can lead to the same rows, and the dead end is searched again.

An `Entry` is such a dead end with the proof that step M35 refuses every order from there (`Hopeless`). These are the parts of the key:

| Part | Compared? | Why |
| --- | --- | --- |
| The rows that are left | yes | without them the search is wrong (`rows_count`) |
| Their order | **no** | step M35 comes to the end for the same rows in any order (`go_perm`) |
| The original places of all unknowns that are still there | yes | they say what the columns mean |
| The hidden unknowns still to go | yes | |
| The limit on rows | only where it was the reason | a failure within 11 rows says nothing about 12 (`limit_counts`). If no unknown was refused for its rows, any limit will do (`limit_free`) |
| The policy | no | the proof is about every order |
| The links that are left | no | an entry only comes from a search that wasn't cut off |

**The places could be left out as well**, since a failure doesn't depend on what the unknowns are called. A trial of this, outside Lean, saved 92 of 18,942 links. So they stay in. **Results aren't remembered**: they do depend on the names (`results_have_names`).

A number computed from the rows, the mark, is compared first. It isn't trusted. A bad mark can only miss an entry.

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `split_iff_parts` | step M29's `split` accepts exactly the rows with 0, 1 and -1, and then only picks rows |
| `go_perm` | step M35's driver comes to the end for some rows exactly if it does for the same rows in another order |
| `Entry.sound` | an entry that fits speaks of the present rows |
| `hopeless_node` | if nothing works after any unknown that can go, no order works |
| `search_same`, `find_same` | where step M43's full search finds an order, this one finds the same. Where it finds that there is none, so does this one. At least as many links are left. **This holds for any memory at the start**, also one from another request |

The replies of `search` and `find` have their proofs as fields. An order comes with step M35's result, and `exhausted` with the proof that every order is refused. So step M43's theorems about results apply unchanged.

## 3. Examples and controls

| Case | Result | In `M59Tests` |
| --- | --- | --- |
| An order is found | the same, after 18 links without a memory, 17 with `asIs` and 16 with `anyOrder` | `found_said` |
| No order | 26, 22 and 20 links | `dead_said` |
| All 24 ways to give the hidden unknowns, with one memory for all | step M43's answer each time | `all_orders` |
| **A forced collision**: only the unknowns are compared | the careless search says that there is no order, and there is one | `rows_count` |
| **The limit is forgotten** | the careless search takes a failure at 11 rows over to 12, wrongly | `limit_counts` |
| A stop after 5 links, and its memory used again | the order is still found | `stop_isnt_failure` |
| No room | nothing is remembered, and the answer is the same | `no_room` |
| Back to all orders | for `dead` step M35 refuses every order with every limit | `dead_never` |

## 4. The measurement

`scripts/m59/run.sh` takes step M43's requests, unchanged, with its limits of 200 rows and 400 links, and the policy `fewest`. The set `large` was also run with 20,000 links. Each search starts with an empty memory. The sets and limits were fixed before the final program. I made it faster twice after a look at the times: the marks came in place of sorted rows, and moments with one hidden unknown are no longer remembered.

**Links, all requests of a set together:**

| Set | Requests | Plain | `asIs` | `anyOrder` | Hits with `anyOrder` |
| --- | ---: | ---: | ---: | ---: | ---: |
| The 45 without a bound | 45 | 25 | 25 | 25 | 0 |
| Fresh, coefficients up to 2 | 2,000 | 538 | 533 | 532 | 16 |
| Unit | 2,000 | 9,853 | 9,706 | 9,571 | 425 |
| Sparse | 2,000 | 28,134 | 24,843 | 20,849 | 3,889 |
| Differences | 1,000 | 4,009 | 4,009 | 4,009 | 0 |
| Large, at most 400 links | 100 | 15,998 | 15,702 | 13,472 | 7,109 |
| Large, at most 20,000 links | 100 | 238,619 | 77,545 | 18,942 | 10,903 |

**What the large set gains.** With 400 links, 82 of its 100 requests come to an answer, against 64. Step M43 left 36 of them open. With 20,000 links all 100 are settled: 65 have an order and 35 have none. No search needed more than 1,196 links.

**Time and storage:**

| Set | Plain, ms | `asIs`, ms | `anyOrder`, ms | Most entries | Most rows in the memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| The 45 | 0.04 | 0.04 | 0.04 | 4 | 12 |
| Fresh | 1.5 | 1.9 | 1.8 | 7 | 54 |
| Unit | 10.4 | 11.8 | 11.6 | 13 | 177 |
| Sparse | 38.1 | 42.4 | 38.6 | 43 | 931 |
| Differences | 6.2 | 6.7 | 6.6 | 0 | 0 |
| Large, 400 links | 37.7 | 64.9 | 74.1 | 224 | 12,225 |
| Large, 20,000 links | 641 | 850 | 125 | 462 | 26,151 |

- The times are for compiled code on one machine, each the least of five runs, one program at a time. Entries and rows are those of `anyOrder`.
- **Most small requests get slower**, since they have no hit: 1,852 of 2,000 in the sparse set. The 463 with a hit take together 1% less.
- With 400 links the large set takes twice the time, but it also answers 18 requests more.
- With 20,000 links 51 of 100 requests get faster and 49 slower. The slower ones are short. The longest search went from 95 to 17 ms.
- `asIs` met the limit of 100,000 rows once. Its entries are compared one after another, up to 3,068 of them, and that took the time it had saved.

**Checks of the runs.** A separate Python program does each search again, with a dictionary for the memory. Answers, links, entries and their rows agree in all 21,735 replies. In the first five sets there is an order exactly where one of all permutations works.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Start without the memory, and turn it on after some hundred links.** That would keep the short searches as fast as they are.
- **P2. A failure also rules out more rows.** If no order works for some rows, none works when rows are added. In the trial outside Lean this saved another 7% of the links, 17,659 against 18,942, but each look-up has to compare sets.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M59Tests`; `scripts/m59/run.sh DIR` (under a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 7377f536 with this step: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M59Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M59Tests`. **Finite checks, not proofs:** section 4, where the search runs as compiled code.

**Open:** the memory is for step M35's chains with coefficients of 1. A search for mixed coefficients isn't part of this step.
