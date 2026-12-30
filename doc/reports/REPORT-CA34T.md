# Report: step CA34T (each selected place once in one text)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34T in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33T](REPORT-CA33T.md) and [CA34N](REPORT-CA34N.md) · Trace [`doc/trace/CA34T.md`](../trace/CA34T.md) · Base `d6949955981e449561bedf41a63a8f6e466423f3` · Sources [`agda/clients/CA34T/`](../../agda/clients/CA34T), [`agda/test/refused/CA34T/`](../../agda/test/refused/CA34T), [`agda/ca34t/`](../../agda/ca34t)

## 1. Answer

**A text for many selected rows can hold each place once, and it still says for every number what CA33T says.** Behind the places stands a reference for each number, or a miss. For every function of the states, reading this text gives each number what CA33T's text and its list of places give. This is proved, and it covers the first row, the rows behind it and anything else.

**With many repeats it is smaller and faster.** 256 numbers from 16 different ones, 128 blocks, median ms for the whole process:

| | CA33T | Each place once |
| --- | --- | --- |
| Symbols of the text | 344,054 | 110,201 |
| Write | 91 | 86 |
| Read, first row of each number | 293 | 117 |
| Read, first row of the first number alone | 225 | 106 |

Of the 110,201 symbols about 95,000 are the plan. For writing the ranges overlap.

**With all numbers different it saves nothing.** The text gets 920 symbols longer for 256 numbers. Reading takes up to 1.5 times the live memory, 21.1 instead of 13.6 MB. For 1,024 different numbers writing takes 248 ms instead of 187, with ranges that overlap, because each place is compared with all others.

**Two different numbers can have one place.** A row number counts rows by the client's keys. If a block doesn't ask for one of these keys, two rows differ only there, and the search has one place for both. My first version compared numbers, and the comparison with the Python account refuted it. Now places are compared.

## 2. How it works

| Module | Content |
| --- | --- |
| `Once` | The format, `write-once`, and `seen`, which reads |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

- **The text** is CA33I's: header, how many places, the places. Behind it come how many numbers and a reference for each: 0 for a miss, and 1 + i for place i. It has version 3.
- **Writing** selects the rows as CA33T does, with any of its rules. Then `distinct` keeps the first of equal places. `same-place` compares the bits of the row first, then the choices, and names only if all bits agree.
- **Reading** compares version, plan, fuel and first decisions once, the fuel in one step as in CA34N. Then `resolved` follows the references. **A reference to no place refuses the whole text** and is named.
- **`seen g`** gives each number a miss or `g` of its state. `g` is a function that the caller chooses, and is applied once for each place. `opened` is `seen` with the state itself.

## 3. What is proved

For every plan code, fuel, first decisions, keys, list of numbers and rule:

| Statement | Name |
| --- | --- |
| **No place is in the text twice,** and `same-place` says yes just when two places are equal | `places-once`, `same-place-only`, `place-itself` |
| The rule for selecting leaves no trace in the text | `same-text` |
| **For every `g` the reply is, number by number, that of CA33T's text and places,** opened in CA34N's way | `as-original` |
| It depends on each number's own row alone | `read-by-numbers` |
| **Without a row there is a miss. With one, the state shows the row's result and goes on as the search does** | `rows-and-rest` |

For every text with any plan, fuel, first decisions, places and references:

| Statement | Name |
| --- | --- |
| The reply is CA33I's for the same places, and then the references. So all of CA33I's refusals hold | `judged` |
| What is accepted follows every reference, and what is named as wrong is in the list of no places | `judges` |
| One reference to no place is enough for a refusal | `no-dangling`, `dangling-refused` |
| No text is accepted both here and by CA33I's or CA32I's reader | `not-several`, `not-single` |

`read-places` says the first for any list of places, also one that no search has found.

## 4. Controls

The numbers 9, 1, 4, 3, 1 with four rows; 9 and 4 have no row. All texts are written by hand.

| Case | What happens | Name |
| --- | --- | --- |
| Text and reply | Two places, references 0 1 0 2 1; miss, row 1, miss, row 3, row 1 | `as-text`, `come-back` |
| A key that the block doesn't ask for | Numbers 5 and 1 share a place. CA33T writes it twice | `two-numbers` |
| References to place 2 of two, also twice, or of none | Refused, and the first wrong one named | `dangles` |
| One reference more or less than said, or none | Malformed | `counts` |
| Fuel 10⁹, and a text with 999,999,999 | Read, and refused | `fuels` |
| CA33T's text here, and this text at CA33I and CA32I | Refused | `other-steps` |

| Wrong account | Refused file |
| --- | --- |
| A repeat has a place of its own | `RepeatHasNoPlaceOfItsOwn` |
| 0 is a reference to the first place | `MissIsNoPlace` |
| Two orders of the numbers say the same | `OtherOrderIsOtherRows` |

Each has a right neighbour next to it. 18 faults planted in `Once.agda` were each refused, such as taking a wrong reference for a miss, comparing only bits, or keeping repeats.

## 5. Compared

[`agda/ca34t/run.py`](../../agda/ca34t/run.py) has its own writer and strict reader in Python, on top of CA33T's account of the rows.

- **12,000 requests agree** with 66,689 numbers, each with two rules drawn at random. A new process reads 1, 3 and all answers for each number, and for the first alone. CA33T's text says the same. This step writes 8,352 places where CA33T writes 26,494. In 961 requests two numbers have one place.
- **188,282 changed texts get the account's verdict.** All 28,626 that were given a reference to no place are refused for it. A reference changed to another place or to a miss is accepted: nobody can see from the text what was asked.

## 6. Counted and measured

Median of seven rounds in ms for the whole process, 128 blocks. "First row" is for each number, "first alone" is the first row of the first number.

| Numbers | Text | Symbols | Write | First row | 8 rows each | First alone | Live MB, reading |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **256, all different** | CA33T | 344,054 | 96 | 310 | 294 | 207 | 13.6 |
| | Once | 344,974 | 110 | 317 | 316 | 225 | 21.1 |
| **1,024, all different** | CA33T | 1,094,391 | 187 | 971 | 1,021 | 590 | 40.6 |
| | Once | 1,098,409 | 248 | 959 | 1,068 | 627 | 57.3 |
| **256 from 64** | CA33T | 344,054 | 91 | 320 | 357 | 215 | 13.6 |
| | Once | 157,205 | 81 | 154 | 162 | 131 | 12.1 |
| **256 from 16** | CA33T | 344,054 | 91 | 293 | 315 | 225 | 13.6 |
| | Once | 110,201 | 86 | 117 | 115 | 106 | 9.8 |
| **256 from 1** | CA33T | 344,054 | 87 | 345 | 366 | 227 | 13.6 |
| | Once | 95,433 | 63 | 103 | 105 | 107 | 9.1 |

- **Reading with repeats:** in all of these the ranges are apart, from 64 different numbers down.
- **Reading without repeats:** the ranges overlap. The live memory is more because all references are checked before the first answer, and the list of answers is held meanwhile.
- **States made again** are as many as there are places, and one if only the first number is wanted. The rest of that time is reading and checking the text.
- **Comparisons:** for n different places n(n+1)/2 to find repeats, as many to number them, and as many steps to follow them. For 1,024 these are 524,800 each.
- With 32 blocks it is similar: 256 numbers from 16 take 32 ms to read instead of 116, and 256 different ones 116 instead of 140, with overlapping ranges.

**How it was measured.** Seven rounds after a warm-up, the order mixed, a new process each time. Starting and stopping take 4.9 ms. Four processors, with nothing else running that I started. Every output was compared. Live data come from one more run with `-A64k -G1`. The limits of 120 s and 3 GB weren't reached. Ranges are in [`times.txt`](../../agda/ca34t/times.txt), counts in [`recorded.txt`](../../agda/ca34t/recorded.txt), samples in [`raw.csv`](../../agda/ca34t/raw.csv).

## 7. Limits

- **The work for thousands of different places grows with their square.** An index over places would avoid that. It needs an order on them, with proofs.
- **A place without a reference is accepted,** and so is one that stands twice in a text that somebody else wrote. Neither changes what a number gets.
- **The first answer waits for the whole text,** as in CA33I, and now for all references.
- As in CA33I, a text is no evidence of what was asked or read.
- The timed plans have no guards, 32 or 128 blocks and names of up to 74 bits.
- **`encode` and `decode` are opaque.** A proof by computation has to open them, as `Controls` does. Otherwise Agda needs more than 5 GB for the theorems.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34t/run.py record'`, and `measure 7 agda/ca34t/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca34t/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d6949955…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this text where numbers repeat, or where the client's keys are more than the blocks ask for.** With a quarter of the numbers different, reading takes half the time.
2. **Keep CA33T's where all rows are known to be different.**
3. **Change nothing shared.** Adopting a format stays Tim's decision.

No decision of Tim's is needed for this step to land.
