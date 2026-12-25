# Report: step M31 (the partition of set E as one theorem)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-562.md`, M31 (PR 588) · base: main d99d0331 · theory: `Cleap/Bridge/M31Query.lean`, `M31Partition.lean` · table: `M31Table.lean` · tests: `M31Tests.lean` · scripts: `scripts/m31` · trace: `doc/trace/M31.md`

**Lean now has one theorem that decides all 562 requests of set E: 110 have a result and 452 have none** (`setE_partition`, `setE_count`, `setE_decided`). Each request has its own evidence, checked by the kernel in the library's build.

- **Before, this was a script's result.** Of the 562, 136 had a proof in the library: step M26's 110 answers, 22 boxes and 4 derivations. The other 426 rested on files and on `join.py`, apart from samples in the tests of single steps.
- **A line of the table has no system.** The check draws the system from the seed and the place, so evidence can only count for the original term.
- **The missing transport is proved for every system**, not one by one: a question about the term is a question about the written rows (`yes_iff`).
- **The parts join by a theorem** (`run_append`). There are eight parts of about 71 requests, and the kernel needs 1.2 to 1.5 seconds for each.

No rule, table, finder or default is changed, and step M30 isn't used.

## 1. What is stated

| Name | Kind | Says |
| --- | --- | --- |
| `Request` | type | a seed, a place, and the question: any result, or one value. `Request.term` is the original term. |
| `Partition requests yes no` | specification | the requests are different; `yes` and `no` together are the requests, each once; those in `yes` have a "yes", those in `no` don't |
| `Partition.unique` | theorem | there is at most one partition of a list of requests, whatever evidence was used |
| `yes_iff` | theorem | the term answers a question with "yes" exactly when natural numbers satisfy the rows of the text, if there is an unknown and each guard has a coefficient for each (`Fits`) |
| `Evidence.sound` | theorem | accepted evidence is right about the term, for both questions |
| `Evidence.agree` | theorem | two accepted pieces for one request never disagree |
| `run_append` | theorem | where a part is accepted, checking the whole is checking the rest from where the part ended |
| `run_partition` | theorem | an accepted table is a partition |
| `setE_partition` | theorem | the 562 requests, with the 110 and the 452 |

**The checks aren't new.** A sum goes to `sumOk` (step M13), a derivation to step M23's `check`, a box to step M25's `judge`. Numbers are put into the rows.

**The drawing is inside the statement.** `systemAt 17 i` is the system at place i. Going from one request to the next, the check skips the systems between them without drawing their guards, and `jump_eq` proves that this loses nothing.

## 2. The evidence

| Witness | Requests | From | In Lean's library before? |
| --- | --- | --- | --- |
| Numbers | 110 | step M26 | yes |
| A sum of guards | 329 | step M17's file | no |
| A sum of guards | 61 | step M24's elimination, worked out again by `join.py` | no |
| A sum of guards | 15 | step M27's, the same way | no for 10; the other 5 had a box |
| A derivation with rounding | 26 | step M23's file, replayed there by a script | no |
| A box | 17 | step M25's check in step M26 | yes |
| A derivation found by hand | 4 | step M26 | yes |

- **One witness for each request.** Where there are several kinds, a sum is taken first, since it is the shortest. For `E:3740`, `E:4048`, `E:6789`, `E:6841` and `E:9137` the box is kept beside the sum, and both are checked.
- **Left out of the table:** the other 392 derivations of step M23, and the sums that a second step also has. They stay in their files, and add nothing to the theorem.

## 3. Cost

| What | Time in the kernel |
| --- | --- |
| The first 5 requests | 0.1 s |
| The first 20 | 0.5 s |
| Each part of 71 (70.25 on average) | 1.2 to 1.5 s |
| All eight parts | 11 s |
| The first 71 in an earlier version, with the rows computed from the term | 4.8 s |

`M31Table` takes 14 s to build, and only this step's tests and the audit import it. These are single runs on 4 cores.

## 4. Controls

All are theorems in `M31Tests`, and each pins the fault with its place.

| Change | Reply |
| --- | --- |
| A line is missing | `missing`, or `another` where a later line comes in its place |
| A line twice; a line too many; a request twice in the list itself | `another`; `extra`; `order` |
| Two lines swapped; the evidence of two lines swapped; the list itself swapped | `another`; `evidence`; `order` |
| Another seed in a line; in a line and its request; everywhere | `another`; `seed`; `evidence`, since the systems are others |
| A line for one value where any result is asked, and the reverse | `another` |
| A sum that excludes the value 1, for any result at `E:642` | `evidence`. For the value 1 it is accepted, and `value_and_any` has both answers. |
| Wrong evidence beside a right witness; a changed point; a point that is too short | `evidence` with its number |

`no_unknown` shows why `yes_iff` needs an unknown. The empty system has no result, and yet its rows for the value 0 hold.

## 5. What is proved, tested, or taken as given

- **Proved:** everything in section 1, for the systems that `systemAt` draws from the seed 17.
- **Tested, not proved:** that `systemAt` draws the systems of step M17's program, which uses Lean's `StdGen`. `Compare.lean` finds 40,000 equal systems, 10,000 for each of four seeds.
- **Taken as given:** that these 562 places are the ones to ask about. They are those that were open when step M17 measured them. The list is compared with its `outcomes.tsv`, and Lean doesn't derive it.
- **Not said:** anything about the other 9,438 systems of set E.

## 6. What this suggests

- **P1. Use `yes_iff` in later steps.** Evidence can then be checked on the written rows, and no comparison of rows for each request is needed.
- **P2. Keep results of this kind as a table with `run`**, in place of a joining script, where a later step rests on them. New evidence can be put beside a witness without touching the theorem.

## 7. Checks

**Commands:** `python3 scripts/m31/table.py --check`, `lake lean scripts/m31/Compare.lean`. `table.py --write` makes the table again.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,186 jobs, on main 0fd9d69b with this step); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on `table.py`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`; the scripts run with `lake lean`, which takes them.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M31Table` and `M31Tests`. No hole, choice, native proof or audit exception.
