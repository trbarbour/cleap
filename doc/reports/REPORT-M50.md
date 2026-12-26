# Report: step M50 (why is a point with large numbers slow to check?)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M50 (PR 692) · base: main 790d90cb, Lean 4.36.0 · module: `Cleap/Bridge/M50Numbers.lean` · tests: `Cleap/Tests/M50Tests.lean` · measurement: `scripts/m50`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M50.md`

**The check writes the largest number out as successors, and the kernel counts them. A check that keeps numbers in binary proves the same claim about the same term in about 20 ms, for 30,000 as for 10^30.** Whether it is adopted is for Tim to decide. This step changes no existing check.

- **Today the kernel needs 130 microseconds and 26 KB for each unit of the largest number**: 4 s for 30,000. Everything else in the check takes under 0.1 s and doesn't grow with the numbers.
- **The new check is equal to the old one, on every term and for every list of numbers.** That is proved, for results, for one value, and for the guard that a refusal names.
- **The claim stays the same**: the original term derives the source's own value. `M50Tests` proves it for 10^30, which no memory could hold as successors.
- **On the 3,892 points of step M40** the kernel takes 138 s in place of 273 s. The slowest falls from 6.0 s to 0.05 s, and the slowest of all is now 0.11 s.
- **Today's check has no safe end.** It takes 21 s at 45,000 and over a minute at 52,000. With 8 GB of address space Lean ends with an error at 59,998.

## 1. Where the time goes

A point is a list of numbers for the private unknowns. Step M40's check binds each number as a value of the source, `Val.ofNat u`. Such a value is `u` nested successors. To use it in a guard, the check counts them with `Val.num?`.

**The first forced expansion is the binding in `valueAt?`** (`Cleap/Bridge/M7Any.lean`), and in the same way in `reachOk` and `firstFail?`:

```lean
| u :: us, ρ, .let_ .free body => valueAt? us (.cons (.ofNat u) ρ) body
```

The binding costs nothing by itself, since the kernel unfolds it only when it is needed. The first guard that reads the unknown needs it: `linVal` asks for `(ρ.get x).num?`.

| Part | What it costs in the kernel |
| --- | --- |
| Building the theorem, with the term and the numbers as literals | 0.1 to 0.5 ms, at any size. The statement and its proof have the same 242 objects at 100 and at 16,384 |
| Counting successors | **about 130 microseconds and 20 unfolded definitions for each unit of the largest number** |
| All the rest: guards, sums, comparisons | 10 to 80 ms, by the number of guards and unknowns, at any size |

- **Only counting grows.** `Val.num?` of the largest number alone takes as long as the whole check: 4.2 and 4.3 s for `chain` at 16,384.
- **Only the largest number counts, and it counts once.** The kernel remembers what it has reduced. So one unknown read by 21 guards costs no more at 30,000 than read by two (4.0 and 3.9 s). Nor do ten unknowns with different numbers up to 30,000 (4.0 s).
- **Large coefficients cost nothing.** They are integers already, which the kernel multiplies in binary.
- **Neither 30,000 nor a power of two is special.** The time is a straight line through both.

## 2. A check in binary, for the same claim

`numberAt?` is the check of `valueAt?` with a list of numbers in place of the environment. It reads the same term and the same guards.

| Theorem | Says |
| --- | --- |
| `valueAt?_eq` | on every term and for every list of numbers, the old check gives the same number, or fails as well |
| `reachOk_eq` | the old check of one value is a comparison of two numbers |
| `firstFail?_eq` | the same guard is named in a refusal |
| `anyResult`, `valueResult` | what it accepts is a result of the **original term**: `Derives ρ e (.ofNat v)`, the claim of step M40 |
| `recoverAny_given` | step M40's reply is found exactly where the new check succeeds |

The value in the claim is still the source's own value, with its successors. The kernel never has to write them out, because `v` stays a number in the statement. `M50Tests` has it for 10^30.

**Public inputs.** `Reads ρ ns` says that `ns` are the numbers of the environment. For an input that is given as a number, `Reads.number` proves this without counting (`at_input`). For any other environment, `read` counts once.

**There was a way already.** Inside step M26's grammar, `answer?_of_rows` proves a result from the linear rows of the term, and these are in binary too. I measured it as `rows`.

| | `rows`, step M26's theorem | `numbers`, new |
| --- | --- | --- |
| Result accepted | yes | yes |
| The value | only where the equation for the result is read | always |
| Refusal | a row fails. No theorem says that the term refuses | the same guard as the old check, proved |
| An input that isn't a total number | outside the grammar | the same reply as the old check |

## 3. Time

Kernel, in milliseconds. The largest number of `chain` is `2m`. "–" is past 8 GB of address space, which happened after about 6 s.

| `m` in `chain`: `m ≤ a ≤ b`, `2b ≤ c ≤ 2m` | `today` | `term` alone | `rows` | `numbers` |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 29 | 23 | 28 | 23 |
| 100 | 46 | 45 | 28 | 22 |
| 1,000 | 278 | 265 | 26 | 22 |
| 4,096 | 1,082 | 1,092 | 28 | 23 |
| 8,192 | 2,089 | 2,110 | 27 | 22 |
| 16,384 | 4,251 | 4,288 | 27 | 23 |
| 29,999 | – | – | 26 | 22 |
| 30,001 | – | – | 26 | 22 |
| 65,536 | – | – | 26 | 21 |
| 131,072 | – | – | 26 | 21 |
| 10^30 | not run | not run | 25 | 21 |
| 2^1000 | not run | not run | 25 | 21 |

| Other shapes | `today` at 0, 1,000, 30,000 | `numbers` at 0, 1,000, 30,000 |
| --- | ---: | ---: |
| one unknown, 2 guards | 12, 124, 3,879 | 11, 12, 12 |
| one unknown, 21 guards | 41, 154, 3,970 | 42, 42, 44 |
| ten unknowns, different numbers | 76, 196, 4,017 | 69, 72, 73 |
| large coefficients, the number 3 | 12, 12, 13 | 10, 11, 12 |

- **At 10^30 the new check takes as long as at 1.** For 2^1000 too.
- **It isn't slower for small numbers** either: up to 1,000 it took at most 1.1 ms longer than `today`, on any shape.
- **Memory:** `today` needs about 26 KB for each unit of the largest number beyond the imports, 0.8 GB for 30,000. `numbers` needs the same at any size.

**Step M40's own points**, all that its script finds without Z3, each once by both checks in one process:

| Kernel, ms: median, 95%, 99%, most | `today` | `numbers` |
| --- | ---: | ---: |
| 3,092 points of step M34's sets | 35, 65, 93, 412 | 32, 58, 73, 109 |
| 800 far points | 101, 628, 1,810, 6,047 | 38, 67, 78, 96 |
| All together | 273 s | 138 s |

- **The kernel accepted all 3,892 by both checks.** The largest number is 37,870, in `L:2675`, where 6.0 s fall to 0.05 s.
- On the older sets, with small numbers, the gain is 7% at the median. 146 points were slower, by 16 ms at most. No far point was.

## 4. Where today's check ends

`one` around 30,000 and beyond, with 13 GB of address space:

| The number | Kernel | Unfolded definitions |
| ---: | ---: | ---: |
| 29,999, 30,000, 30,001 | 4.4, 5.4, 6.2 s | 600,696, 600,716, 600,736 |
| 32,767, 32,768, 32,769 | 4.8, 4.5, 4.4 s | 656,056, 656,076, 656,096 |
| 40,000 | 5.6 s | 800,716 |
| 42,000 | 7.2 s | 840,716 |
| 45,000 | **21 s** | 900,716 |
| 52,000 | **over 60 s** | |

Single times differ by a third or more, so the three beside 30,000 say nothing about a step there.

- **After 40,000 the time rises steeply, and the number of unfolded definitions doesn't.** So the kernel does the same work more slowly. I don't know why.
- **With the 8 GB of the protocol the process ends** at a largest number of 59,998, after 6 s: Lean runs out of memory, which no command can catch.
- **With a small stack it is refused sooner**: with 4 MB for a thread, `Val.num?` of 20,000 is "deep recursion". A larger stack doesn't shorten the 21 s at 45,000.

## 5. Refusals

| Case, on `chain` | Refused at | Sizes |
| --- | --- | --- |
| Each number one too small | guard 1 | 100, 1,000, 30,000, 10^30 |
| The right numbers in the wrong order | guard 2 | the same |
| The last guard one tighter: it holds up to the number before, and fails at the largest | guard 4 | the same |
| Too few numbers; another value than the result | no result | 10^30, in `M50Tests` |

Every way that ended named the same guard. `today` and `term` ran at the first three sizes, and passed 8 GB at 30,000 in the last two of the first three rows, where a number is 60,000.

Zero is accepted where it is a result (`zero`).

## 6. The rule, and what I suggest

The protocol's rule holds in all four parts:

1. Every way says the same wherever it ends.
2. Up to 1,000 the new check is at most 1.1 ms slower. 10 ms were allowed.
3. At 10^30 it takes 21 ms and at 1 it takes 23 ms.
4. On step M40's points it is faster at the median, on both kinds.

`rows` meets the first three as well, and I didn't run it on step M40's points. **It needs no new check, so it is enough for a client that only wants to know that there is a result.** It can't name a refusal with a proof, and it stays inside the grammar.

**P1 is adopted**, also for the finders of `#logic_neg_show`: Tim approved it on 26 December 2026, and step M50A did it (`doc/trace/M50A.md`). The text below is from before.

For Tim to decide:

- **P1. Where a client hands numbers to the library, check them by `numbers`.** Replace nothing: `valueAt?`, `reachOk` and their theorems stay, and the new check is proved equal to them. This is a small change in step M40's or M26's check, and doesn't touch the command by itself.
- **P2. The smallest interface change for the command** is to give `Env` its inputs as numbers, by `Reads.number`, where they are written as numbers. Otherwise a public input of 30,000 costs its 4 s however the point is checked. The search and the rules read inputs as well (`numIx`, `numAt?`), and they would need the same. I haven't measured the command.
- **P3. Don't change `Val`.** The claim keeps the source's own values. Only the way to compute with them changes.

How large the numbers in users' requests are isn't known. The checked-in ones are small, and there the gain is a few milliseconds.

## 7. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Verification apart from finding | the numbers are given; no search is run |
| Fixed shape, varied size, both sides of 30,000, powers of two | sections 1, 3 and 4 |
| Cost by reification, numeral reduction and checking | section 1 |
| A private lemma for the same claim about the original term | section 2 |
| Zero, off by one, wrong order, a guard false only at the largest value | section 5; `M50Tests` |
| Kernel time, expression size, proof profile | section 3; `sizes.tsv` has the objects, nodes, and the definitions unfolded most |
| The earliest forced expansion, a minimal interface | sections 1 and 6 |

**Commands:** `scripts/m50/run.sh DIR`, about half an hour. **Raw data:** `sizes.tsv`, `wider.tsv`, `replay.tsv` and `summary.txt` in `scripts/m50`.

**Changed after the protocol was fixed:** listed at its end.

**Machine:** a cloud container with 4 processors, Intel Xeon at 2.60 GHz, 15 GB. A few text checks ran beside the first sizes of `chain`, up to 100.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M50Tests` and required of each theorem of the measurement.

**Trusted:** Lean's kernel, with its built-in arithmetic on natural numbers, which every use of a number literal trusts already. The scripts for the times.

**Run locally**, all with exit code 0: after the merge of main, `lake build --wfail` (2,361 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the text checks `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat` and `check-trace`, `import-bounds.py`, `gen-e3-company.py --check`, `value_readers.py`, and `lake build --wfail` in `scripts/m50`. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Open:** the cause of the steep rise after 40,000; numbers in a public input, through the whole command.
