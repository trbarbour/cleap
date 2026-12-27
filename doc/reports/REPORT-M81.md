# Report: step M81 (the weakest equation that fixes the whole message)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M81 (PR 811) · base: main with steps M65 (PR 794) and M67 (PR 804), Lean 4.36.0 · module: `Cleap/Bridge/M81Shown.lean` · tests: `Cleap/Tests/M81Tests.lean` · trace: `doc/trace/M81.md` · the protocol was fixed before the comparison, in `scripts/m81/PROTOCOL.md`

**A smaller equation than the whole reply is enough, and it passes step M65's gate.** The kernel confirms the reply without its last part, the rule left out, and checks cheap evidence that there is none. A theorem gives the whole displayed reply from the two. So nothing is left open.

- **No client request is more than 100 ms slower than today**, and the median falls by a quarter, from 258 to 194 ms. Neither of step M65's two equations passed this. The command as adopted misses it on two requests of 7 and 20 s (section 8).
- **`core`, the equation on hold, can't fix the message.** That is proved: it accepts a record that hides a rule which would have answered.
- **All 2,155 changed records are refused.**
- **On difficult requests it neither gains nor loses:** 44 of 63 are shown, as by today's command, in 393 s against 394. The 19 that today's command can't show aren't shown by any equation. They need another reader, such as step M72's second process.

The study changed no table and no command. **Adopted:** Tim chose P1 of section 6 on 26 December 2026, and step M81A puts it into the command (`doc/trace/M81A.md`).

## 1. The weakest equality

`#logic_neg_show` displays a reply. Step M65 made all of it one record: the round, the rules' names, the cuts, the status, the detail and the rule left out.

- **The message is a function of the record.** `valueText` and `anyText` are ordinary functions, and `value_factors`, `any_factors` say that they show nothing of the number of the round.
- **The weakest equality** that keeps the message for all names, and each claim, is `SameShown`. Equality of all fields but the round implies it (`same_of_view`). So equal records are more than is needed: `round_unseen` has two that differ only in the round.
- **I didn't prove that no field can be simplified further.** For three fields `scripts/m81/Factor.lean` has two records that differ only there and show different messages: the rule left out, the detail, the cuts.
- **Where the theorems are.** Those that name the texts are in `scripts/m81/Factor.lean`, outside the library. Lean's own functions on strings use the axiom of choice in their proofs, so a statement about the text depends on it. The library's theorems speak of any text that shows nothing of the round (`Factors`), and they don't use choice.

## 2. The message doesn't factor through `core`

`core` is step M65's faster equation. It says nothing about a rule beside the table that would have answered.

`core_hides` proves the gap: a record that names such a rule has the same core as one that hides it, and they claim different things. `no_factor` in `scripts/m81/Factor.lean` says it for the text: no function of the core gives the message. So `core` alone can't be enough, however it is confirmed.

This matters for three of the 216 client requests. With `core`, a record that hides their rule is accepted.

## 3. `core` and a little evidence are enough

What is missing is one fact: no rule beside the table answers. `exact` gets it by repeating the search for such a rule in the kernel, and that costs up to 0.7 s. Three cheaper ways give the same fact:

| Case | What the kernel checks beside `core` | Client requests |
| --- | --- | --- |
| The status is an answer | nothing. No rule is looked for then | 187 |
| No rule is left out, and fractions satisfy the guards | the fractions. They stand for the search for a sum (step M67). The rule for parities is run | 18 |
| No rule is left out, but no fractions exist | the search, once, in the kernel only | 8 |
| A rule is left out | the whole record, as in `exact`. A small program foresees this case | 3 |

**`value_exact` and `any_exact`: from `core` and the evidence follows the equation with the whole reply**, the same as in `exact`. So nothing is left open. I call this way `shown`.

The third case is rare: the search for a sum misses some systems that have no solution.

**There is no fallback to running the search as a program.** The fractions are found by an ordinary program, and the kernel checks them.

## 4. Controls

Each of the 216 client requests, with one part of its record changed, and with the evidence for the right record:

| Changed | Refused |
| --- | ---: |
| the rule left out: hidden, or another one named | 219 of 219 |
| the cuts | 216 of 216 |
| the status, the value | 293 of 293 |
| the source of a result, which holds the witnesses | 179 of 179 |
| the detail, or no detail | 322 of 322 |
| another explanation that is also true, or none | 926 of 926 |
| **All** | **2,155 of 2,155** |

Every unchanged record is accepted. `core` alone accepts the three records that hide a rule.

## 5. Times

Milliseconds: the median, the 95th percentile, the most, and seconds for all. `today` is `#logic_neg_show`; `exact` and `core` are step M65's; all messages are the same.

| 216 client requests | Time | All | Over 100 ms slower than today |
| --- | ---: | ---: | --- |
| `today` | 258, 3,832, 20,807 | 181.4 | |
| `exact` | 192, 3,515, 20,843 | 163.1 | 6 requests, by up to 630 ms |
| `core` | 193, 3,181, 20,866 | 159.5 | 1 request, by 136 ms |
| **`shown`** | **194, 3,136, 20,876** | **157.4** | **none**; the worst loses 94 ms of 3,832 |

By the way in which `shown` confirms, seconds for all:

| Case | Requests | `today` | `exact` | `core` | `shown` |
| --- | ---: | ---: | ---: | ---: | ---: |
| an answer | 187 | 87.6 | 73.7 | 73.7 | 73.6 |
| fractions | 18 | 64.3 | 62.8 | 61.9 | 61.0 |
| the search, in the kernel only | 8 | 20.1 | 19.5 | 16.7 | 15.7 |
| a rule is left out | 3 | 9.5 | 7.1 | 7.2 | 7.1 |

- Finding the evidence takes at most 42 ms, and half a second for all 216 together.
- **How sure the gate is.** 30 requests count with eight runs, the others with four. The three nearest to the limit lose 94, 82 and 69 ms. Single runs of the slowest request, of 21 s, differ by over 2 s.
- **One change after the four rounds.** At first two of the three requests with a rule left out were over 100 ms slower, because the kernel was asked about evidence that can't exist. The case is now foreseen. The 29 requests that this touches were all timed again by every way, and only those runs count for them.

**The 63 generated requests**, each in a new process, once:

| | `today` | `exact` | `core` | `shown` |
| --- | ---: | ---: | ---: | ---: |
| shown | 44 | 44 | 44 | 44 |
| of the 19 difficult ones | 0 | 0 | 0 | 0 |
| … recursion depth in `Meta` | 18 | 18 | 18 | 18 |
| … over 150 s | 1 | 1 | 1 | 1 |
| the 44: median and most, in ms | 651, 42,134 | 637, 46,018 | 648, 48,608 | 639, 45,527 |
| the 44: seconds for all | 393.6 | 386.3 | 407.9 | 393.3 |

- **Nine of the 44 are more than 100 ms slower with `shown`**, the worst by 4.9 s of 32. `exact` has eight and `core` nine such. They ran once each, and these runs differ by seconds, so I read little into single ones. Step M65 found about 7% more on the slowest ones too, and its cause is still unknown.
- **The gate is about client requests only.** I name this because the slowest generated ones may lose a little.

## 6. For Tim to decide

The rule fixed before was step M65's gate: the same messages, no request lost, the median lower by a fifth at least, and no client request more than 100 ms slower. **`shown` passes, so I propose it.**

- **P1. Adopt `shown` in `#logic_neg_show`** in place of the equation on hold. The finished change on the branch `claude/m65-command-equation` has the reading and the text already. It would get the evidence, the two theorems and the case of a rule left out. The displayed reply is then confirmed as a whole, which today's command doesn't do.
- **P2. Or keep today's command.** Nothing is wrong with it. It confirms the reply part by part, more slowly at the median.

I don't propose `core` any more. `shown` says more and isn't slower.

## 7. Checks

| What the brief asks | Evidence |
| --- | --- |
| The weakest equality | section 1 |
| A factorisation through the core projection | section 2: there is none, proved |
| Left-out rules, two valid reasons, changed cuts, swapped witnesses | section 4 |
| The smallest proved projection against exact and current readers, M65's gate | section 5 |
| All 19 difficult cases, failures counted apart | section 5 |
| No interpreter fallback | section 3 |

**Commands:** `scripts/m81/run.sh DIR`, about two hours. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m81`.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, doing nothing else during the timing.

**Assumptions:** none beyond the theorems' own. **Axioms:** `propext` and `Quot.sound` at most in the library. The theorems about the texts also depend on `Classical.choice`, through Lean's functions on strings. **Trusted:** Lean's kernel, `Meta`'s reading only for what is proposed, and the clock.

**First failure:** the first form of `shown`, on `gap()` and `cutLess(0)`, before the change of section 5.

**Open:** the cause of the small losses on the slowest requests, and requests of real users.

## 8. After the adoption (step M81A)

The command itself, against step M65's copy of the command as it was, on all client requests. Each ran twice, and the two texts are compared each time. All messages are the same.

| 216 client requests | Median | All |
| --- | ---: | ---: |
| before | 261 ms | 179.0 s |
| after | 189 ms | 156.6 s |

**One finding of section 5 doesn't hold up.** Four requests looked more than 100 ms slower, and ran six more times. By those medians `priced(2, 3) 3`, the slowest of all, takes 19.8 s instead of 19.1 s, and
`pinnedBy(1) 1` 6.7 s instead of 6.6 s. `pinnedOff() 1` and `halves(7) 0` lose about 80 ms. So the gate's last condition, no request more than 100 ms slower, is missed by one request clearly
and by one narrowly. In section 5 the noise between runs of `priced` hid it: there, too, its fastest run of `shown` is 0.4 s behind the fastest of `today`. The cause is still open. The largest gains are 1.1 to 1.5 s, on requests of a few seconds.

**Raw data:** `adopted.tsv` and `adopted-repeats.tsv` in `scripts/m81`, made by `compare.py DIR adopted`.
