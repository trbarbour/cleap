# Report: step CA38O (a check of the input before any number is made of it)

1 January 2027 · Claude for Timothy Barbour · Brief CA38O in `doc/TASK-AGDA-CA38.md` (#1701) · Trace [`doc/trace/CA38O.md`](../trace/CA38O.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38O/`](../../agda/clients/CA38O), [`agda/test/refused/CA38O/`](../../agda/test/refused/CA38O), [`agda/ca38o/`](../../agda/ca38o)

## 1. Answer

CA37O limits the steps of a policy and the size of its numbers. But before its first step somebody has turned digits into numbers, and a single numeral of 64,000 digits costs more than a second there. Here a check stands in front of CA37O's client, with two limits: the line has at most L characters, and no numeral has more than D digits.

- **Nothing is turned into a number before the whole line has passed.** That includes CA37O's own limits, which are numerals of the line, and the limits of this check.
- **A line that passes gets CA37O's answer,** since it goes on unchanged.
- **After that no number of 10^D or more is made from the text,** and at most L digits are read.
- **Zeros in front are no digits.** A numeral is refused exactly if its value is 10^D or more, and not because of how it is written. A token of 500,000 zeros and a 9 is the number 9, if the line may be that long.
- **A huge numeral that nothing reads** is refused like any other. CA37O's client passed over it.

**The order of the answers.** The first one that holds is given:

| | Answer | Holds if | Would a larger limit help? |
| ---: | --- | --- | --- |
| 1 | too long | the line has more than L characters. Nothing behind them is looked at | L may |
| 2 | malformed | some numeral is empty, or has something else than digits | none |
| 3 | too many digits | all are numerals, and one has more than D digits | D does |
| 4 | not a request | the numbers are no request of CA37O's client | none |
| 5 | too large, or undecided | the policy made or read a number above M, or its steps ran out, whichever comes first | M or the steps may |

## 2. How it works

`CA38O.Check` goes through the character codes once. For the numeral in which it is, it keeps only how many digits may still come. So the only numbers in it are counters that go down from L and D, and the codes. `CA38O.Program` gives CA37O's client the line if the verdict is `fine`, and prints the verdict otherwise.

L and D come on a line of their own, from whoever runs the client. They are numerals, too, and so that line goes through the same check first, with 20 characters and 6 digits that are fixed in the program.

As in CA37O, the state is worked out at each character by a choice with two equal branches. Otherwise the client would keep the whole line until its end.

## 3. What is proved

For all lines and limits. What a numeral is worth is said by CA21D's reader, which is landed.

| Statement | Name |
| --- | --- |
| The verdict is that of a plain rule: the length of the line, and then the value of each numeral against 10^D | `Right.is-plain` |
| What each of the four verdicts says of the line, and that only one of them can hold | `Means.means`, `only-one` |
| Behind character L + 1 nothing matters | `looks-no-further` |
| If a line is fine, each number that is made while its numerals are read digit by digit is below 10^D | `all-small`, `made-is` |
| No more numbers are made than the line has characters | `few` |
| Larger limits never refuse what was fine, and never help a malformed line | `larger`, `stays-malformed` |
| A line that is fine gets the answer of CA37O's client, for every text | `Lines.as-before` |

`as-before` is checked by the study, but it isn't in the audited core, because the client works on text.

**Not proved:**

- That CA37O's client reads a numeral as CA21D's reader does. Its reader, `Asking.number`, has its loop in a local function that no other module can name. So `all-small` and `few` are about the landed reader of CA21D, and that both agree is tested (section 5). That an accepted line keeps its meaning doesn't depend on this.
- That a character is a digit for `Asking.number` exactly if its code is from 48 to 57. Agda knows nothing of its characters.
- Time and live data.

## 4. Small cases

All results are written by hand in `Controls`, on codes, and in `Lines`, on text. The policies there grant the 9 rows that are left, a numeral, or twice the rows.

| L | D | The line | Answer |
| ---: | ---: | --- | --- |
| 24 | 2 | 24 characters, and M = 36 | 9 rows |
| 23 | 2 | the same | too long |
| 24 | 1 | the same | too many digits |
| 99 | 1 | 39 zeros and a 9 | 9 rows |
| 99 | 3 | 1000 behind the grant | too many digits. Without the check 9 rows |
| 99 | 3 | 1000 as the steps, or as M | too many digits |
| 10 | 1 | too long, with an x and with 1000 | too long |
| 99 | 1 | with 1x and with 1000 | malformed |
| 99 | 1 | 1000 in something that is no request | too many digits |
| 99 | 4 | the same | not a request |
| 99 | 4 | 1000 with M = 9, and no step | undecided |
| 99 | 4 | the same with one step | too large |
| 99 | 1 | 9 + 9 with M = 9 | too large. The sum is made by the program, and isn't in the text |

**Checks that must fail,** each with an accepted neighbour in the same file: `ZerosCount`, the zeros of 007 taken for digits. `SizeFirst`, a line that is malformed and has too many digits. `OneLonger`, a line with one character too many.

**The closed proofs** are in `Controls` and `Lines`, which no other module of the step imports. `Controls` is in `agda/ca38o/roots.txt`, and both are in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped at `Controls`: `fine != too-long`.

## 5. The compiled client

The model in `run.py check` splits a line with Python's `split` and compares Python's integers with 10^D. It has no count of digits and no notion of zeros in front. CA37O's model says what its client answers. No proof is compiled in.

- **45,969 drawn lines,** right and wrong, have the verdict of the model. 2,972 that are too long are also malformed, and 1,469 that are malformed also have a numeral that is too large. Among the characters are signs, a tab, accents and a digit of another script.
- **100,000 requests** for 20,000 lines of CA37O's own comparison: with limits that are just enough, with zeros put in front of the numerals, and without the check the answer is the expected one. One character or one digit less is refused.
- **Extremes:** 500,000 zeros and a 9; 100,000 digits that nothing reads, as the steps, and as M; and a line of 5,000,000 characters. All answers are as in section 1.

**GHC's own counts** agree with the model in six runs:

| Line | L | D | Answer | Characters looked at | Digits made into numbers | Steps |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| 10 digits behind 80 zeros, 112 characters | 200 | 10 | too large | 112 | 100 | 1 |
| The same | 200 | 9 | too many digits | 112 | 0 | 0 |
| The same | 50 | 10 | too long | 50 | 0 | 0 |
| The same with an x at its end | 200 | 10 | malformed | 113 | 0 | 0 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4.6 ms (4.5 to 4.8). All samples are in [`agda/ca38o/recorded/`](../../agda/ca38o/recorded).

| Line | Without the check: median ms (range) | Checked | Answer | MB, without and with | Most live MB |
| --- | ---: | ---: | --- | ---: | ---: |
| 2,000 pages of 10 rows | 18.2 (17.7 to 36.1) | 18.1 (17.2 to 19.4) | as before | 24 and 24 | 0.2 and 0.2 |
| A numeral of 16,000 digits, D = 20 | 47.3 (46.1 to 53.3) | 7.2 (6.9 to 7.3) | too many digits | 112 and 5 | 1.1 and 0.05 |
| The same, D = 16,000 | the same | 51.2 (48.2 to 52.8) | too large | 112 and 118 | 1.1 and 1.1 |
| 100,000 digits that nothing reads, D = 20 | 14.9 (14.1 to 16.6) | 12.5 (12.2 to 13.9) | too many digits | 16 and 32 | 3.4 and 0.2 |
| 100,000 zeros and a 9, D = 1 | 22.6 (21.8 to 30.5) | 29.2 (28.8 to 32.0) | as before | 25 and 57 | 6.6 and 6.6 |
| 5,000,000 characters, L = 200 | not tried | 37.8 (37.4 to 39.0) | too long | 12 | 5.2 |

MB are allocated. The most live data is from a separate run in which every collection is a complete one (`-G1`).

**The check costs about 0.1 µs for each character.** For a usual request that can't be measured.

**What D is good for.** All lines here have 64,000 digits in numerals of the same length, and the policy uses each one:

| Digits of each numeral | Without the check: median ms (range) | Checked | The check alone |
| ---: | ---: | ---: | ---: |
| 16 | 25 (24 to 28) | 34 (32 to 41) | 15 (15 to 16) |
| 1,000 | 30 (28 to 36) | 34 (31 to 38) | 12 (11 to 12) |
| 16,000 | 236 (221 to 244) | 240 (232 to 274) | 12 (12 to 13) |
| 64,000 | 1,137 (1,106 to 1,275) | 1,136 (1,111 to 1,170) | 16 (16 to 18) |

With the same length of the line the time grows with the length of a single numeral. So L alone isn't enough, unless it is small. One run with a numeral of 100,000 digits was stopped by the tool's limits for a run, 60 s and 4 GB, so these lines have 64,000 digits. It wasn't looked into which of the two it was.

## 6. What is done before the first step, and by whom

| Work | Bounded by |
| --- | --- |
| The line with the limits | 21 characters looked at, and two numerals of at most 6 digits that count |
| The check | L + 1 characters, and no number but its counters |
| CA37O's client splits the line | L characters |
| It makes the numbers | at most L digits, each a multiplication by 10 and an addition on numbers below 10^D |
| It reads the program out of the numbers | no more than one pass over at most L numbers. This isn't modelled |

A program of at most L characters has fewer than L numerals. So M, the steps and all inputs are below 10^D. What the policy itself may cost then is CA37O's subject.

**Outside the model:**

- **Whoever reads the text.** `ca38o/Main` reads its whole input before the first line is checked. For 5,000,000 characters that is most of the 38 ms and all of the 5 MB, though the check looks at 201 of them. A server has to limit what it takes from a connection.
- **Whoever writes the line.**
- **The producer of the pages:** the search, lists that are made before they are sent, and the numbers in the rows. As in CA35O to CA37O, no limit here says anything about them.

## 7. Other limits

- `too many digits` says that a larger D helps with reading. Whether the line is a request is known only then.
- The digits are 0 to 9, separated by single blanks, as CA37O's client wants them. A tab, a sign or a blank at the end makes a line malformed.
- One compiler. That a state is worked out at each character is measured, and not proved.

## 8. Recommendation

1. For programs of strangers use all limits: L and D for the text, and the steps and M for the run. D = 20 is enough for numbers of 64 bits, and about 300 digits are CA37O's 1,000 bits.
2. Limit what is read from a connection before the text is there. This check comes too late for that.
3. Nothing in Saved is changed, and no adoption is proposed. If `Asking` is changed for another reason, a name for the loop in `number` would let the last gap in section 3 be closed.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca38o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca38o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
