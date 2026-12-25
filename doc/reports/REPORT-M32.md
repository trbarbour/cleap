# Report: step M32 (is a cache of reusable rules worth it)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-562.md`, M32 (PR 588) · base: main a3242fe, with step M28 (PR 581), Lean 4.36.0 · model and proofs: `Cleap/Bridge/M32Cache.lean` · tests: `M32Tests.lean` · measurement: `scripts/m32` · trace: `doc/trace/M32.md`

**A cache in compiled code isn't worth it. In Lean's kernel it pays from the second value of the same request on, and there one theorem for each request does the same without a cache.**

- **Compiled code:** the search it would save takes about 20 µs. At best a cache saved a fifth to a third of the time on different values, and it lost time as soon as requests alternated.
- **Kernel:** a value from a kept set costs 0.9 ms, against 55 ms for a derivation of its own.
- **It is safe.** Every hit is licensed by the rows of the request itself, and a miss only costs time. Both are proved.
- **The period needs a limit.** It can be as large as a coefficient, and the cost of the set grows with it.

No rule, table, certificate or default is changed.

## 1. What is kept, and for whom

An entry has the rules of one derivation, M28's set of values, and a **key**: the guards with their constants, the number and order of the unknowns, the equation of the result, and the format. It answers a request only if the keys are equal.

| Change to the request | What happens | In `M32Tests` |
| --- | --- | --- |
| One constant: `w + 2u + 2v = 8` in place of 7 | miss. A hit would be wrong, since 2 is excluded for 7 and is a result for 8 | `changed_guard` |
| Other order of unknowns or guards, one more unknown, another result, another format | miss | `other_keys` |

Some of the changed requests mean the same as the first. They cost a new search, and no more.

## 2. What is proved

| Statement | Where |
| --- | --- |
| Behind each hit is a derivation from the rows of this request that M23's `check` accepts | `licensed` |
| So the value isn't a result | `answers_excl` |
| What is excluded without a cache is excluded with every cache, whatever it keeps | `serve_direct` |
| What a cache adds comes from an entry with the key of the request | `serve_hit` |
| There are never more entries than the limit | the type `Cache` |

**Two things can't be written down at all.** An entry needs a proof of its set, so there is no unchecked one. And an answer is "excluded" with a proof, or "open" with a reason. There is no answer "it is a result".

The example with the holes shows why this matters. After the request for 0 the cache answers 2 and 100. The value 1 is a result, and stays open (`hole`). The value 9 is outside the set too, but another derivation excludes it, and that one is then kept as a second entry (`outside`).

## 3. Compiled code

These are the 852 recorded requests about a value, with M23's search. Times are in microseconds.

| Part | Median | Most |
| --- | ---: | ---: |
| Rows of a request, needed with and without a cache | 4.9 | 17 |
| Search | 19 | 79 |
| Check of the derivation | 3.4 | 22 |
| Set of values, with its period | 9.9 | 182 |
| Hit from a set | 0.7 | 2.9 |
| Hit from the rules alone | 6.6 | 29 |

And whole workloads, in milliseconds. "Places" is the limit on entries.

| Requests | Number | No cache | 1 place | 16 | 256 | 2000 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Each recorded value once | 852 | 30 | 39 | 39 | 54 | 58 |
| The same value 10 times | 8,520 | 283 | 73 | 71 | 58 | 89 |
| Values 0 to 20, one request after another | 12,579 | 368 | 240 | 275 | 373 | 418 |
| Values 0 to 20, all requests in turn | 12,579 | 288 | 383 | 555 | 763 | 1,097 |

- **A single request loses** the cost of the set.
- **More than half of the values from 0 to 20 are open.** 6,658 of 12,579 have no derivation. For these the search runs every time.
- **When requests alternate, a small cache never hits**, and a large one is read through from the front. An index by a hash would save the reading. The best case, one place and no reading, shows the most that this could bring: 35% in this run and 21% in another.

**Memory:** an entry has 191 words in the median and 406 at most, by my count of constructors and fields. 704 entries have 150,021 words, about 1.2 MB. An M23 derivation for one value has 161.

## 4. The kernel

`Kernel.lean` takes 78 of the requests, among them the ten with a division. Times are in milliseconds.

| Theorem | Median | Most |
| --- | ---: | ---: |
| One value from its own derivation | 55 | 106 |
| The set, once for each request | 55 | 654 |
| One value from the theorem about the set | **0.9** | 1.3 |
| The same for another term with the same rows | 78 | 109 |
| The same, with the first key written down before | 47 | 67 |

**The set pays from the second value on**, for 77 of the 78 requests. The other is A:13958. The count is of different values. For the same value again, its first theorem will do.

**A hit across two terms gains almost nothing.** Nearly all the time goes into working out the rows from the term, and equal keys need just that. So the useful unit is the request as it is written, and the theorem about its set can stand under a name beside it. A search through keys isn't needed.

## 5. The period

M28 looks for the least period by trying 1, 2, 3 and so on. `grow` starts with 1 and multiplies by what a failed division lacks. On all 852 requests it gives the same period. That it is always the least isn't proved, and nothing depends on it, since `reach` checks the period again.

| Request | Product of divisors | Period | Set in the kernel | Cheaper than single derivations from |
| --- | ---: | ---: | ---: | --- |
| A:13958 at 0 | 600 | 20 | the most of all, 654 ms | 7 values, and its set has one |
| `x + 8u = 9` | 64 | 8 | 101 ms | 3 values |
| `x + 32u = 33` | 1,024 | 32 | 341 ms | 9 values |
| `x + 128u = 129` | 16,384 | 128 | 909 ms | 33 values |

`x + m·u = m + 1` has the period `m` with five lines. So a short request can have a set of any size. At `m = 2048` it has 6,279 words and takes 3.3 ms in compiled code.

**With a limit there is no set above it.** The rules are kept without one and are worked out for each value, which claims no more than they show (`limits`). A limit of 8 fits these figures: at 8 a set pays from the third value.

## 6. What I'd do

1. **No cache in the search.** There is little to save.
2. **If a table is to answer many values of one request, state the set once** as a theorem of that request, with M28's `checkReach` and a limit of 8 on the period. This is a decision about tables, and Tim's.
3. **For large periods, a theorem about one remainder** would cost the same as one value and cover endlessly many. M28 has the lemma (`lastRow_iff`). I didn't try it.

## 7. Acceptance and trust

| Brief | Evidence | Kind |
| --- | --- | --- |
| Key, no positive claim, licence, fallback | sections 1 and 2 | theorems and types; examples in the kernel |
| Construction, lookup, memory, break-even | sections 3 and 4 | measurements on one machine |
| Limits on the period | section 5 | examples in the kernel; measurements |
| Parity hole, A:13958, repeated and single requests, a changed guard | `hole`, `limits`, the workloads, `changed_guard` | examples; measurements |

**How sure the times are:** compiled times differed by up to 40% between two runs on this shared machine, and the kernel's by up to a third. The conclusions rest on larger differences, except the third in section 3.

**Trusted:** Lean's kernel. The examples use `decide +kernel`. The search isn't trusted. The memory is a count, not a measurement.

**Not claimed:** that these requests are like those of a real client. They are the random systems of step M13.

## 8. Checks

**To repeat the measurement**, after `lake build`: `scripts/m32/run.sh DIR`, about two minutes.

**Run locally**, all with exit code 0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** the groups of `scripts/test-checks.sh`, and the self-tests of the integration scripts, none of which this step touches.

**Shared files touched:** `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, regenerated by `lake exe inventory --write`.
