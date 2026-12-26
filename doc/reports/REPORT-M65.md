# Report: step M65 (one equation for a whole reply)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M65 (PR 726) · base: main cf83846a, Lean 4.36.0 · module: `Cleap/Bridge/M65Reply.lean` · tests: `Cleap/Tests/M65Tests.lean` · measurement: `scripts/m65`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M65.md`

**Yes. The command can read a complete reply as one record and let the kernel confirm it by one equation. No search runs as a program, and nothing new is trusted.** Whether the command should do so is for Tim to decide. This step changes no command. **Afterwards:** Tim chose the stronger form of step M81 instead of `core`, on 26 December 2026 (`doc/trace/M81A.md`).

- **The messages stay the same, byte for byte**, on all 216 checked-in requests and on the 44 of 63 generated ones that can be shown at all. All 216 are also shown under Lean's default limits.
- **The median falls from 285 to 212 ms**, by a quarter. All 216 together take 178 s and not 201 s.
- **The gain is for quick requests.** Today's command asks the kernel two to five times, and the equation asks once. Where a request takes over ten seconds, nothing is gained. The generated ones lost about 7% there.
- **The equation confirms more than today's command.** It also says that no rule beside the table would have answered. That costs up to 0.7 s on a few requests. A slightly weaker equation, `core`, leaves this one claim out, as today's command does. It loses at most 0.26 s, on requests that take over six seconds. **I would take `core`.**
- **The equation refuses every changed record**, 2,155 in all, also those where another explanation that is true took the place of the displayed one.

## 1. What was built

`#logic_neg_show` takes a reply apart by reduction in `Meta`, one part at a time. The kernel then confirms the status, the cuts and each explanation, each by a theorem of its own. The private command `m65_show` does this instead:

1. **Read.** One ordinary function, `valueReply` or `anyReply`, gives everything that is shown as one record. `Meta` reduces it to a literal.
2. **Decode.** The literal becomes data, and the message is made from that data.
3. **Confirm.** The kernel checks one equation: the function's reply to this answer is this literal. Only then is the message shown.

If the record can't be read, or the kernel refuses it, `#logic_neg_show` runs instead. The kernel has the heartbeat limit of the options. Nothing is imported from step M47, whose record was the model for this one.

**The message comes from the literal that the kernel confirmed.** In step M47 the interpreter made both from one value. Here the decoder reads the confirmed literal itself.

**One option has to change for the reading: smart unfolding is off.** With it, `Meta` can't reduce the list of cuts, because a match inside `List.append` is then tried with instances only. That is why today's command guesses the cuts and tries up to four candidates in the kernel.

## 2. Valid, and exact

A record can be true of an answer without being the reply that the command displays. The two are kept apart:

| | What the kernel checks | Theorem |
| --- | --- | --- |
| **Valid** | each part of the record is true of this answer | `ValueValid`, `AnyValid` |
| **Exact** | the record is the function's reply | an equation, and `of_eq` derives *valid* from it |
| **Core** | the same equation, but a record that names no rule left out doesn't say that there is none | `of_core` derives *valid* from it too |

**A valid record can differ from the displayed one only in the explanation and in the rule left out** (`fixed`). The round, the names of the rules, the cuts and the status are the answer's own.

**What a valid status says of the request itself** is `ValueValid.says` and `AnyValid.says`: a result is derived with these private numbers, an excluded value isn't derived, and a miss says only that the checker returned nothing.

`other_reason` has an example. "Is 5 a result?" has no answer, and the displayed reason is that the result isn't read. That the guards have no cycle is true as well. The record with this other explanation is valid, and the equation refuses it.

## 3. Wrong records

On each of the 216 client requests, one part of the true record was changed before the kernel saw it. Not every reply has every part.

| Changed | Records | `exact` refuses | `core` refuses | Refused as not valid |
| --- | ---: | ---: | ---: | ---: |
| The value, or a certificate's guard | 77 | 77 | 77 | 77 |
| The source: private numbers, law or rule | 179 | 179 | 179 | 179 |
| The status | 216 | 216 | 216 | 216 |
| The cuts | 216 | 216 | 216 | 216 |
| The explanation, by one that isn't true as a rule | 216 | 216 | 216 | 211 |
| The rule left out, by another | 216 | 216 | 216 | 212 |
| The explanation isn't mentioned | 106 | 106 | 106 | 0 |
| The rule left out isn't mentioned | 3 | 3 | **0** | 0 |
| **Another explanation that is true** | 926 | 926 | 926 | 0 |
| Nothing | 216 | 0 | 0 | 0 |

- **`exact` refused all 2,155 changed records, and accepted each true one.** `core` differs only where it should: on the three requests that name a rule left out, it accepts a record that doesn't mention it.
- **All 926 other explanations are valid, and none is accepted as the reply.** 14 of them name a different reason, 40 a different reason for the guards, and most say that there is no cycle or no tree.
- **Nine changed records turned out to be true**: five explanations and four rules. The kernel is right to accept them as valid, and the equations refuse them. Step M47 met the same nine.

`Check.lean` tests the command itself: two messages, six refusals after which today's command answers, the same request again without a trace of them, a reply that depends on an axiom, and a limit that is too small.

## 4. Cost

The median, the 95th percentile and the most, in milliseconds.

**The 216 client requests** through their own generated commands, in one process, each the median of three runs:

| Whole command | Time | All together |
| --- | ---: | ---: |
| Today | 285, 4,359, 23,831 | 201 s |
| `exact` | 212, 3,705, 23,450 | 178 s |
| `core` | 214, 3,418, 22,598 | 173 s |

| Step | Today | `exact` | `core` |
| --- | ---: | ---: | ---: |
| Read by `Meta` | 105, 2,078, 12,568 | 112, 1,974, 13,402 | 114, 1,970, 12,397 |
| Kernel | 157, 1,858, 11,199 | 94, 1,735, 10,062 | 94, 1,584, 10,194 |
| The rest | about 34 | about 4 | about 4 |

| Today's reading takes | Requests | Today | `exact` | `core` |
| --- | ---: | ---: | ---: | ---: |
| under 100 ms | 98 | 170, 276, 303 | 144, 187, 225 | 145, 189, 227 |
| 100 ms to 1 s | 101 | 533, 1,731, 2,630 | 410, 1,456, 2,334 | 402, 1,453, 1,939 |
| 1 s or more | 17 | 4,546, 23,831, 23,831 | 4,246, 23,450, 23,450 | 4,251, 22,598, 22,598 |

**The requests that lost time.** Three runs of a slow request differ by more than the 100 ms that the rule allows. So I ran the 14 requests where an arm's median was over 30 ms above today's eight more times. The table has the medians of all eleven runs, and in brackets the spread of the differences within a run, without the two smallest and the two largest.

| Request | Today | `exact` adds | `core` adds |
| --- | ---: | ---: | ---: |
| `under(100, 200)` 49 | 2,729 | **668** (619 to 668) | 63 (24 to 101) |
| `three(4, 1)` any | 2,353 | **287** (262 to 287) | −290 (−329 to −287) |
| `pinned()` 1 | 6,427 | **275** (119 to 328) | **257** (116 to 259) |
| `pinnedBy(1)` 1 | 6,799 | **221** (−12 to 228) | **106** (17 to 233) |
| `chased()` 1 | 809 | **152** (130 to 154) | 34 (23 to 43) |
| `three(100, 33)` any | 2,893 | **132** (108 to 160) | −394 (−475 to −407) |
| the other eight | 490 to 4,103 | at most 96 | at most 96 |

- **`exact` loses more than 100 ms on six requests, and the kernel accounts for it.** On four of them `core` is 0.1 to 0.6 s quicker than `exact`. There the search for a rule beside the table is the cause: only `exact` makes the kernel repeat it, because only `exact` says that there is none.
- **`core` loses more than 100 ms on two**, 4% and 2% of requests that take over six seconds. This part is also in `exact`. I don't know its cause. It looks like the loss on the slowest generated requests below.
- **Five requests that seemed to lose more than 100 ms in three runs** lose less than that in eleven.

**The generated requests**, 63 of the 151 from step M33's sample, each in a new process, once:

| 44 that all three show | Today | `exact` | `core` |
| --- | ---: | ---: | ---: |
| Whole command | 662, 32,847, 42,955 | 600, 35,183, 45,389 | 601, 35,337, 44,156 |
| Read by `Meta` | 302, 18,017, 21,138 | 295, 18,769, 21,935 | 300, 18,874, 21,001 |
| Kernel | 311, 14,788, 21,796 | 296, 16,406, 23,443 | 292, 17,286, 23,149 |
| Memory of the process, MB | 1,860, 4,058, 4,505 | 1,876, 5,000, 5,439 | 1,875, 5,000, 5,447 |

- **33 of the 44 got quicker**, by 7% at the median. Ten got slower by more than 100 ms, by 2.4 s of 43 s at worst with `exact`. One of `core` lost 6.5 s in the kernel. `exact` asks the kernel for more and didn't lose that there, so I take it for a disturbance. It ran once.
- **On the slowest requests both equations cost about 7% more**, half of it in the reading and half in the kernel, and the process is about a fifth larger. I don't know the cause. One guess is that a single large proof keeps more in the caches than several small ones.

## 5. What can't be read

- **19 of the 63 generated requests are shown by none of the three.** On 18 the reduction in `Meta` exceeds its recursion depth, and one passes 120 s. They were chosen because today's command couldn't show them. A run of the search shows them all (step M47).
- **Large inputs stop at the same place.** `sum2` works up to 3,000 with both, 7.1 and 4.5 s for one value and 4.9 and 2.3 s for any. At 10,000 both exceed the recursion depth, and no message is shown. For one value the request itself already fails to elaborate.
- **A reply that depends on an axiom** isn't read, and today's command doesn't read it either.
- **Everything is reported as an error or as today's answer.** No process ended. That is the difference from running the search, which can overflow the stack.

## 6. The rule, and what I suggest

The protocol's rule, step by step:

1. **Holds.** Where both show something the message is the same, and the controls ended as required.
2. **Holds.** Every client request is shown by both, also under the default limit of 200,000 heartbeats.
3. **Holds.** The median falls by 26% with `exact` and by 25% with `core`. A fifth was asked for.
4. **Fails**: for `exact` on six requests, and for `core` on two. Section 4 names them. The cause is known for four of the six, and not for the two of `core`.

So neither arm passes outright. The rule prefers `exact` only where both pass. Since `core` fails on two requests by at most 4% of their time, and confirms everything that today's command confirms, I would choose `core`.

**The smallest change**, for Tim to decide:

1. Put `valueReply` and `anyReply` with their two equations into the library, beside `outcomeReason` and the other explaining functions.
2. In `#logic_neg_show`, replace the reading part by part by one reduction of this record, with smart unfolding off and otherwise the options of today.
3. Replace the separate checks after it by one equation. If the kernel refuses it, that is an error, as today.
4. The text stays as it is. It is a function of the same data.

No rule, table, search or public syntax changes. `Read.lean` has about 200 lines for this, most of them for the decoder.

**Which equation.** `core` for the display. The claim "no other rule would have answered" isn't shown to the user, so its confirmation can be left out, as it is today. Where a user wants it, `exact` is the same code with one word changed.

**It isn't a cure for slow requests.** There nearly all the time is one full reduction in `Meta` and one replay in the kernel, and the equation still needs both. Steps M39, M47 and M67 are about these two.

## 7. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| A private reader, only by `Meta`, for a complete record | section 1; `scripts/m65/Read.lean` |
| One equality to the original reply, with ordinary limits | section 1; section 4, all 216 under the default limit |
| No interpreter, no new trust, no import from M47 | the reader's imports; the axioms below |
| Validity apart from exact display | section 2; `fixed`, `other_reason`, `missing_reason` |
| The whole route timed against today's command | section 4 |
| Exact messages, named witness, rule, explanation, alternatives, cuts | the messages are the same on every request; section 3 |
| Each field changed, and a different true explanation | section 3 |
| Unreadable cases, and losses above 100 ms | sections 5 and 4 |
| Rollback and retry | the kernel's check leaves the environment as it was; `Check.lean` |

**Commands:** `scripts/m65/run.sh DIR`, about two hours. **Raw data:** `client.tsv`, `repeats.tsv`, `limits.tsv`, `generated.tsv`, `controls.tsv`, `large.tsv` and `summary.txt` in `scripts/m65`.

**Changed after the protocol was fixed:** the eight more runs, listed at its end.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz. During the client's three rounds nothing else ran but the editing of text. **During the generated requests small builds of another step ran beside them** at low priority, on other processors. Each request there ran once, so its times are the less reliable ones.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M65Tests` and required of each theorem of the measurement.

**Trusted:** Lean's kernel for every theorem. The decoder and the text for the message: nothing proves that the English says what the theorem says, today as well as here.

**Open:** why the slowest requests cost 7% more; and whether the times hold in an editor, where a file's process already has more in its memory.
