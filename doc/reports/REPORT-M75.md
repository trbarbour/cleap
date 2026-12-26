# Report: step M75 (paying once for the first half of step M51's finder)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M75 (PR 811) · base: main ebae4568, Lean 4.36.0 · finder: `Cleap/Bridge/M75Once.lean` · tests: `M75Tests.lean` · measurement: `scripts/m75` · trace: `doc/trace/M75.md`

**The compiled step M51 runs its first half twice on every request, also when that half has the answer at once. Passing the first result on as a value repairs it, and nothing else changes.** On step M51's 161,261 requests the time falls from 24.4 to 16.8 s, which is 31%.

- **Proved for all requests and limits:** the repaired finder is the same function (`find_same`). Reply, evidence, reported work and the state at the end are step M51's.
- **The count is 2 before and 1 after**, by two observations that don't depend on each other: every path through the emitted C code, and every call in the linked program on 164,261 requests.
- **Many projections of one value cost nothing.** Step M51's own text with a name for the first half runs it once, and is as fast.
- **The report of work was right for one run.** Step M51 says 21 simplex steps where its program does 30.
- **A small patch for step M51 is ready** (`scripts/m75/retire.patch`). On a copy all proofs and tests of step M51 pass unchanged.

No rule, table, command or default is changed, and step M51 itself isn't either.

## 1. What the compiled step M51 does

Its text names the first half three times: for the reply, for the work, and in `after` for the simplex steps that are left. As a function that is one value. The compiler shares some of these and not others:

| Path | Runs | Why |
| --- | ---: | --- |
| The first half has an answer | 2 | one for the reply and, after the branch, one for the work |
| It stops | 2 | the work is shared with the reply here, but `after` is a function of its own and runs the first half again |

Step M63 saw the second case only. The first one is the larger loss: nine requests in ten end there.

| Observation | Of what | Result |
| --- | --- | --- |
| `emitted.py` | every path through the C code of `find`, `seek` and `seekValue`, through each branch, case and jump | step M51: 2 on all. This step and step M41: 1 on all |
| `m75count` | each call of step M30's finder in the linked program. The linker sends it through a counter (`count.c`), so neither source nor emitted code is touched | the same, on 164,261 requests, and on 12,000 runs with small limits |
| `M75Tests.paid` | the twin of section 2, by the kernel | the same |

## 2. The repair

| Design choice | Instead of | Why |
| --- | --- | --- |
| The first half's result is an argument of `join` | a local name | an argument is evaluated before the call, whatever the compiler shares. The name works too with this compiler (`named`), but that is an observation |
| Equality of the whole result | equality of the replies | it carries over every theorem of step M51 in one line |
| The count is a theorem about a twin, whose first half is an action that logs itself | a number in the finder's state | a function has no number of runs. The twin has, and without its log it is the finder (`original_value`) |

| Theorem | Says |
| --- | --- |
| `find_same`, `seek_same`, `seekValue_same` | the same function as step M51's |
| `original_runs` | the twin of step M51's program pays for the first half twice, on every request |
| `once_runs` | the twin of the repaired one pays once |
| `original_value`, `once_value` | the twins return what the finders return |
| `seek_excl`, `seekValue_excl`, `seek_result` | the replies hold for the original term |

**That the twin does what the compiled step M51 does isn't a theorem.** It is read off the emitted code, and the counter agrees.

**A broken repair** (`forgetful`): it runs the first half once and forgets its work, so the second half starts with all the simplex steps. With a limit of 20 it answers after 9 + 12 steps and reports 12, where step M51 stops. So a count of 1 alone doesn't make a repair right.

## 3. Time

`scripts/m75/PROTOCOL.md` was fixed before the first full run. All ways have 8 rounds, 2,000 simplex steps, 60 facts, 1,000 lines and dominance. All times are sums over the requests.

| Requests | Number | Step M51 | One run | Saved | First half alone |
| --- | ---: | ---: | ---: | ---: | ---: |
| **step M51's, all** | 161,261 | 24.4 s | 16.8 s | **31%** | 7.6 s |
| answered by the first half | 146,442 | 5.9 s | 3.0 s | 48% | 3.0 s |
| answered by the second half | 14,693 | 16.4 s | 11.9 s | 27% | 4.4 s |
| stopped | 126 | 2.1 s | 1.8 s | 14% | 0.2 s |
| **new ones, all** | 3,000 | 8.5 s | 6.9 s | **19%** | 1.6 s |

- **The saving is the time of the first half**, within 1% on both sets. So nothing else costs less or more.
- **Tail:** the slowest 1% begins at 1.6 ms instead of 2.3 ms on the old set, and at 44 ms instead of 47 ms on the new one.
- **Slower with one run:** 68 of 164,261 requests, by 2.7 ms at most. The program does strictly less there, so this is noise.
- **Rule:** same results, one run on every path, and less time on both sets. The repair is recommended.

**What this says about step M51's report.** It gives the same time for step M41 and for dominance. The rows named "step M41" are its own finder with dominance and eviction off, and that one runs the first half twice as well. I still have the data of that run: on the requests of its table 19.3 s with both off, 19.2 s with dominance, and 13.8 s for step M41's real finder. The conclusion stays true with one run each: 16.8 s with dominance against 16.6 s for step M41's real finder. As it is compiled today, step M51 needs 24.4 s, 47% more.

## 4. What this suggests

- **P1. Apply `retire.patch` when step M51's finder is next revised**, or let clients call `M75Once.find`. Neither is done here.
- **P2. Look for the same fault elsewhere.** A quick search through the emitted code of the Bridge modules, for the same call with the same arguments twice on one path, also names `LeastPoint.rows` (it calls `Step.next` twice), `LeastPoint.coversFrom` and `M27Both.earlyBy`. I haven't checked or measured these, and a second call may be cheap there. The search doesn't see a repetition across two functions, such as `after`. `LeastPoint.rows` is worth a look, since every request goes through that module.
- **P3. For a function whose result is used more than once: give it to the next function as an argument.** Equality proofs can't find this fault, because both programs are the same function.

All systems are generated. How often users' queries come to this finder isn't known.

## 5. Checks, trusted inputs, and what is open

**Commands:** `scripts/m75/run.sh DIR` (about 15 minutes, after `lake build`). `scripts/m75/recorded.txt` is the output behind this report. For the patch: apply it to a copy of the checkout and run `lake build Cleap.Bridge.M51Tests` there.

| What | By |
| --- | --- |
| Equal results | the theorem `find_same`, and `summary.py` on the compiled programs: every field, and a hash of the whole state |
| The number of runs | `emitted.py` and `m75count`, see section 1 |
| Each kind of reply: at once, by the second half, and stops at the rounds, steps, facts and lines | `M75Tests` in the kernel, and `held` with four sets of small limits |

**Timing:** one container with 4 cores, compiled Lean, five runs of each way, every second one in the reverse order, the median for each request. In the last quarter of the time a few short Lean checks ran beside it. Runs of the same way differed by up to 15%. Allocations weren't measured.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base ebae4568: `lake build --wfail` (2,467 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m75/lakefile.toml`. Another compiler may share more or less.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M75Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the counts also the C compiler and the linker, or else the reader of C code in `emitted.py`. The harness declares one foreign function, the counter, outside the library.

**Open:** nothing of the brief. Step M58, which isn't in main, has the same text and needs the same repair.
