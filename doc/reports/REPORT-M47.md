# Report: step M47 (can the command read a reply by running the search?)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M47 (PR 692) · base: main 790d90cb, Lean 4.36.0 · module: `Cleap/Bridge/M47Reply.lean` · tests: `Cleap/Tests/M47Tests.lean` · measurement: `scripts/m47`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M47.md`

**Yes. The search can run as a program, and the kernel still confirms every claim shown. By the rule fixed beforehand, use the run for slow requests, not for all.** This is for Tim to decide. This step changes no command.

- **The messages stay the same, byte for byte**, on all 216 checked-in requests and on the 132 generated ones that today's command could show.
- **The run also showed the 19 generated requests that today's command couldn't**, of 151. On 18 of them the reduction in `Meta` exceeds its recursion depth, and one passed 120 s.
- **All 216 checked-in requests together take 93 s and not 180 s.** The median falls from 259 to 178 ms, by 31%. I had asked for a third, and for no loss over 100 ms, and one request loses 103 ms. So both conditions fail narrowly.
- **Confirming the whole reply by one equation saves time by itself**, also without a run: 259 to 184 ms at the median (simulated). It refused all 1,120 replies that I made wrong.
- **The run has a danger that today's reading doesn't have.** With an input of a million it overflows the stack, and Lean ends. It needs a limit on the size of numbers before it goes into a command.

## 1. What was built

`#logic_neg_show` takes a reply apart by reduction in `Meta`, one part at a time. Then the kernel confirms each part. The private `m47_show` has three steps instead:

1. **Execute.** One ordinary function, `valueReply` or `anyReply`, makes the whole reply as a record. Lean's interpreter runs it.
2. **Convert.** The record becomes a literal term.
3. **Confirm.** The kernel checks a theorem about that literal and the original answer. Only then is a message shown.

If the search can't run, or the kernel refuses the record, `#logic_neg_show` runs instead. The search, the table and the messages are today's, and M30's finder isn't used.

The record can be confirmed in two ways:

| Way | What the kernel checks | An omitted reason |
| --- | --- | --- |
| **One equation** | the function's reply on this answer *is* the record | refused |
| **Part by part** | each part of the record is true of this answer | accepted |

`ValueHolds.of_eq` and `AnyHolds.of_eq` derive the second from the first. **I prefer the equation**, because it also refuses a reply that leaves something out.

## 2. Which theorem justifies what is shown

The confirmed theorem is `ValueHolds ans r` or `AnyHolds ans r`, for the literal record `r`. Its fields are:

| Shown | Field | What it says |
| --- | --- | --- |
| Result, exclusion, or no answer | `status` | the outcome's status is this one. `says` turns that into a statement about the request, see below |
| The private numbers of a result | `status` | these very numbers reach the value (`Reaches`) |
| Where a result for any request comes from | `status` | the answer carries this law, or this supplied witness |
| The rule and its certificate | `status` | this rule is in the table, and its condition holds |
| The reason, the alternatives, the cycle, the tree | `detail` | the explaining function (`outcomeReason`, `outcomeTree` and so on) returns exactly this |
| A rule beside the table | `leftOut` | the search for a rule left out returns this one |
| The cuts | `cuts` | the round of this answer has exactly these cuts |
| The round, the table's rules | `round`, `names` | they are the answer's own |

**What a status says of the request** (`ValueHolds.says`, `AnyHolds.says`), for any answer of that type, however it was made:

| Status | Statement |
| --- | --- |
| A result | the value is derived; for any result it is also total |
| Certified, or excluded | the value is **not** derived |
| No rule applies | no rule of the table has its condition met |
| No certificate found | the checker returned nothing. **It says nothing about results** |
| The input isn't total | exactly that |

Three things that no theorem covers, today as well as here:

- **The words.** The message is an ordinary function of the record. Nothing proves that the English says what the theorem says.
- **The step from the record to its literal.** The interpreter makes both the message and the literal from one record. If the conversion were wrong, the kernel would check another record than the one in the message. A version for the library should make the message from the literal that was confirmed.
- **An explanation proves nothing by itself.** The theorem says that the explaining function returned it, not that it is the only reason.

## 3. Wrong proposals

One part of the true record was changed before the kernel saw it, on each of the 216 client requests. Not every reply has every part, so some stayed the same.

| Changed | Requests | Refused by the equation | Refused part by part |
| --- | ---: | ---: | ---: |
| The value, or a certificate's guard | 77 | 77 | 77 |
| The source: private numbers, law or rule | 179 | 179 | 179 |
| The status | 216 | 216 | 216 |
| The cuts | 216 | 216 | 216 |
| The explanation | 216 | 216 | **211** |
| The rule left out | 216 | 216 | **212** |
| Nothing | 216 | 0 | 0 |

**The equation refused all 1,120 changed records.** Where a part was false, both ways name it.

**Nine changed records passed part by part, and the kernel is right to accept them.** I had expected a refusal. The changed part happens to be true: for `parity(0)` the rule `guardsClash` proves that there is no result, and the rule `parity`, which isn't in the table, would prove it too. The function doesn't report that, because the question is settled. No false claim is shown, but the message would have a line too many. With an omitted reason it would have one too few (`missing_reason`). So the equation is the better confirmation.

`Check.lean` tests the command itself: the message, four refusals with the fallback, the same request again without a trace of them, and a search that has no code.

## 4. Cost

Each entry has the median, the 95th percentile and the most, in milliseconds.

**The 216 checked-in client requests**, all in one process, each the median of three runs:

| Whole command | Time | All together |
| --- | ---: | ---: |
| Today | 259, 3,708, 20,930 | 179.5 s |
| Run, one equation | 178, 1,707, 9,527 | 92.9 s |
| Run, part by part | 177, 1,563, 9,524 | 89.7 s |
| `Meta` as today, then one equation (simulated) | 184, 3,444, 20,318 | 156.2 s |

| Step | Today | Run, one equation |
| --- | ---: | ---: |
| Elaborate the answer | in the reading | 2, 3, 13 |
| Make code for the generated definitions | none | 1, 1, 2 |
| Read by `Meta`, or run | 100, 1,848, 11,673 | 90, 156, 877 |
| Of the run: the literal and the message, timed apart | none | 0.9, 1.3, 1.8 |
| Make the statement | in the confirmation | 2, 3, 3 |
| Kernel | 135, 1,685, 9,236 | 80, 1,560, 8,641 |

| Today's reading takes | Requests | Today | Run, one equation |
| --- | ---: | ---: | ---: |
| under 100 ms | 107 | 162, 248, 273 | 152, 174, 185 |
| 100 ms to 1 s | 93 | 505, 1,594, 2,283 | 259, 767, 865 |
| 1 s or more | 16 | 4,531, 20,930, 20,930 | 2,048, 9,527, 9,527 |

- **The conversion costs next to nothing**: about 1 ms, and 2.7 ms at most on the generated requests, where the search takes up to 4.1 s. One more run without the kernel gave these numbers (`steps.tsv`).
- **There are two separate gains.** At the median nearly all of it comes from asking the kernel once. On slow requests most of it comes from the run.
- **One equation isn't always cheaper than the parts.** On four requests the kernel took 0.1 to 0.9 s longer for it, 1.5 s and not 0.6 s for `nested(13, 12)`. Deciding the equation by its instance took as long, so the form of the proof isn't the cause. Probably it is that the function also computes the explanations that it then leaves out.
- **A run costs about 75 ms before it does anything.** That is loading into the interpreter: the search itself, repeated five times in one run, added 1 to 2 ms each time. So 51 of the 216 requests got slower, by 103 ms at worst.
- **The kernel's replay is now the largest part**, 69 of 93 s. The status, the cuts and the explanations all need the full reduction in the kernel. Only evidence that is cheaper to check than to find would help there, as steps M33 and M39 found for a miss.

**The 151 generated requests of step M33's sample**, each in a new process, once:

| 132 that both show | Today | Run, one equation |
| --- | ---: | ---: |
| Whole command | 632, 40,323, 103,807 | 533, 17,271, 45,820 |
| All together | 1,104 s | 533 s |
| Read by `Meta`, or run | 304, 21,547, 56,719 | 180, 1,736, 3,406 |
| Kernel | 306, 18,703, 47,060 | 273, 16,507, 43,310 |
| Memory beyond the same process without the request: median, most | 61 MB, 6.0 GB | 74 MB, 6.0 GB |

- **The 19 that only the run shows** take 32 s at the median and 79 s at most, of which the run is 5.5 s at most.
- **22 of the 132 got slower**, by 579 ms at worst. There the run itself took up to 1.1 s where `Meta` needed 0.5 s. A program evaluates its arguments first, and `Meta` only what is needed.
- The generated systems have no generated command. Their definitions are made as `#logic_neg_table` makes them.

## 5. Where it fails first

`sum2` with larger inputs, each in a new process with a limit of 50 s and 9 GB. The time is that of the process, with about 0.7 s for its imports.

| Request | Size | Today | Run |
| --- | ---: | --- | --- |
| Is `n` a result? | 1,000 | 3.1 s | 1.6 s |
| | 3,000 | 7.4 s | 3.1 s |
| | 10,000 | **refused**: recursion depth | 8.1 s |
| | 30,000 | refused, the same | **refused** while elaborating the request, before any run |
| Any result at `n`? | 1,000 | 2.3 s | 1.1 s |
| | 3,000 | 6.2 s | 1.8 s |
| | 10,000 | **refused**: recursion depth | 4.1 s |
| | 30,000 | refused, the same | 8.3 s |
| | 100,000 | refused, the same | **no end** within 50 s; the run took 0.4 s of it, the rest is the kernel |
| | 1,000,000 | refused, the same | **Lean ends** (exit 134): stack overflow in the interpreter |

**What a run can do that reduction can't:**

- **End the process.** A stack overflow in the interpreter isn't an error that a command can catch. So there is no fallback, and in an editor the file's process is lost.
- **Run on.** A run isn't counted by `maxHeartbeats`: 2.4 s of allocations in a small test cost 9 thousand heartbeats, with 3 million allowed. A search that is long, not deep, would only end by itself.
- **Fail to get code.** A request with a constant that has no code falls back to today's command (`Check.lean`).

**Two limits of this harness, which a library version must not copy.** It gives the kernel no heartbeat limit, and that is why the request at 100,000 didn't stop. And it needs `unsafe` for `evalExpr`, which `check-forbidden.sh` refuses in the library.

**Lean 4.36 doesn't compile an imported definition later.** `#logic_neg_table` makes definitions without code, and the compiler looks for the code of an imported one only in its own module. So the harness compiles copies under another name, about 1 ms for all of them, and drops them after the run. The kernel's theorem is about the originals.

## 6. The rule, and what I suggest

The protocol's rule, step by step:

1. **Holds.** Each message is the same, and every false record is refused. The nine that passed part by part were true.
2. **Fails narrowly.** The median falls by 31%, and a third was asked for.
3. **Fails narrowly.** One request loses 103 ms, and 100 ms were allowed.
4. **Holds with one exception.** Every request that can't be run falls back, but not one that overflows the stack.

If only 2 or 3 fails, the rule says: use it above a size. One simple form reads by `Meta` for at most 75 ms and then runs. Simulated, that takes 101 s for all client requests and loses 87 ms at worst, but saves almost nothing at the median, since it adds the 75 ms.

The size that the data show is the time that `Meta` needs. Where that was 100 ms or more, all 109 client requests gained, by 61 ms at least. The generated ones lost up to 0.6 s there, on 21 of 115. Where it was a second or more, none lost in either set.

For Tim to decide:

- **P1. Confirm a reply by one equation, and keep reading it by `Meta`.** This needs no run and no new trust, and brings most of the gain at the median. Three requests lose 0.1 to 0.5 s (simulated).
- **P2. Run the search where `Meta` doesn't finish within a budget**, between 0.1 and 1 s. This halves the slow requests, and shows those that `Meta` can't read. It needs three things first: a limit on the numbers of a request before the run, the kernel's usual heartbeat limit, and a rule for `evalExpr` in the library.
- **P3. After that, only the kernel's work is left to save.** It is three quarters of the time with a run. A miss needs evidence that is cheaper to check than the search, as step M39's proposal for M30 has it.

## 7. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Run the search, convert its reply, confirm in the kernel | section 1; `scripts/m47/Execute.lean` |
| The theorem for each field, with a miss, cuts and a reason | section 2; `M47Tests` `miss_holds`, `gap_holds`, `gap_says` |
| Exact witnesses | the messages are the same, private numbers included; `wrong_source` |
| Fields that still need the full reduction | section 4: in the kernel all of status, cuts and explanations; in `Meta` none |
| Comparison with `Meta` on checked-in and generated requests | section 4 |
| Value, source, status and a cut made wrong, refusal, fallback, retry | section 3; `Check.lean` |
| Costs apart | section 4 |
| No result of the run used as a proof | the theorem is about the original answer; axioms below |

**Commands:** `scripts/m47/run.sh DIR`, about two hours. **Raw data:** `client.tsv`, `steps.tsv`, `controls.tsv`, `generated.tsv`, `large.tsv` and `summary.txt` in `scripts/m47`.

**Changed after the protocol was fixed:** listed at its end. **Tried by hand, not in `run.sh`:** the proof of the equation by its instance on 19 requests, the count of heartbeats of a run, and the time of the run alone at 100,000.

**Machine:** a cloud container with 4 processors, 15 GB, Intel Xeon at 2.60 GHz, with nothing else running during the timings.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M47Tests` and required of each theorem of the measurement.

**Trusted:** Lean's kernel for every theorem. The interpreter, the conversion and the text for the message, as section 2 says. The compiler and the scripts for the times.

**Run locally**, all with exit code 0: `lake build --wfail` (2,317 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, `check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`, `value_readers.py`, `Check.lean`, and `mypy --strict` on the scripts. All of it after main was merged; the measurement was made before that, on the base above. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.
