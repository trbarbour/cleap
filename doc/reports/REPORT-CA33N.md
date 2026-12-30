# Report: step CA33N (which comparisons walk through a number that a user gives)

29 December 2026 · Claude for Timothy Barbour · Brief CA33N in [`doc/TASK-AGDA-CA33.md`](https://github.com/trbarbour/cleap/pull/1378) (PR 1378) · Audits [CA32N](REPORT-CA32N.md), [CA32Q](REPORT-CA32Q.md) and [CA32I](REPORT-CA32I.md) · Trace [`doc/trace/CA33N.md`](../trace/CA33N.md) · Base `5a3df3da` · Sources [`agda/clients/CA33N/`](../../agda/clients/CA33N), [`agda/test/refused/CA33N/`](../../agda/test/refused/CA33N), [`agda/ca33n/`](../../agda/ca33n)

## 1. Answer

**Three places walk through a large number that a user gives,** out of 39 that I tried. Each takes many seconds at 10^9, on data of a few nodes:

| Where | What | Kind | Time at 10^9 |
| --- | --- | --- | --- |
| CA32N, two calls about one tree | the fuel in the labels, by `_≟_` | equality | 11.3 s |
| CA32I, going on from a saved place | the fuel in the text, by `same-nat` | equality | 11.3 s |
| CA32Q, the amount due | written and read as a number of the source language, by `numᴸ` and `numeral?` | traversal | 2.9 s at 10^7; not done after 20 s at 10^9 |

**I replaced the first one in a private copy.** The two calls take 4.5 ms instead of 11.3 s, and every session is proved to be CA32N's, step by step.

**The second one has the same cure.** That `same-nat` and the builtin `_==_` agree is proved here. I changed only one place, as the brief says. (Step [CA34N](REPORT-CA34N.md) has since made `same-nat` the builtin. So `recorded.txt` now has 59 functions and 36 numbers without growth, where this report says 60 and 35. The times here are from before.)

**The third one is no comparison,** so faster arithmetic doesn't help it. The number itself has one constructor for each unit.

**No order comparison walks through a large limit.** Each stops at the smaller number, and that counts data. **No length in CA32I's text does either:** a length that is too large ends with the text.

## 2. How I looked

**In the generated Haskell** for the three programs I listed each function that a program can reach and that takes one off a number. There are 60. Each has a judgement in `run.py`, and the check fails if one is missing or new:

| Judgement | Functions |
| --- | --- |
| Equality of two whole numbers | 2: `_≟_`, `same-nat` |
| Order. It stops at the smaller number, which counts data | 5: `≤-or-more`, `at-most`, `greater`, `lesser`, `bigger` |
| Makes a number of the source language | 1: `numᴸ` |
| One unit for each step of a search, a reader or a list of answers | 17 |
| One unit for each unknown, key, bit, digit or entry that is there | 27 |
| Makes the tree that a name means | 2 |
| A proof about data, not entered more often for a larger number | 4 |
| Takes off one, once | 2 |

**In the compiled programs** I gave each number that a user can choose the values 1,000 and 3,000, and listed the functions that are entered at least 1,000 times more:

| Number | Entered more, with both counts |
| --- | --- |
| CA32N: the fuel of two calls | `_≟_` 1,010 and 3,010 |
| CA32I: the fuel of a place and of its request | `same-nat` 1,001 and 3,001 |
| CA32Q: the amount due, with the capped or the installed client | `numeral?` 1,001 and 3,001, `numᴸ` 1,008 and 3,008, `suc-of`; for the installed one `keysᴺ` too |
| The other 35 | none |

The 35 are CA32N's three limits, places, work and promises; CA32Q's budget, fuel, probes and credit with three clients, and the amount due with the ordinary search; CA32I's answers to pass over or to show, and all 13 numbers of the text, seven of them lengths.

**The second half was needed.** `numeral?` takes nothing off a number. It goes down a value of the source language, so the list of the first half doesn't have it.

**What I left out:** CA32Q's bounds of draws, and the size in the name of a tree of CA32N. They say how large the data is, so the work with it is meant.

## 3. The replacement

`Equal.same-number` decides the equality of two numbers with the builtin `_==_`, which CA32I uses already for its version. It gives a proof too, because the shelf needs one to hand out a summary. That proof goes through all units. **The compiled program doesn't make it:** Agda's compiler erases proofs of equality, and the generated function is one `eqInt`. GHC counts one entry instead of 3,000.

**In Agda itself the proof is still made** when a closed case finds a summary. Such a case with a fuel of 10^9 ran out of memory. The control uses 9, and 10^9 only for labels that differ.

`Shelf` has new versions of the functions that compare labels: `same-label`, `take-out` with its two helpers, `one-call`, `one-step` and `session`. All others are CA32N's own, and so are the types.

| Statement | Name |
| --- | --- |
| **Every session is CA32N's:** replies, streams, declared visits, and the shelf after each step | `ShelfRight.same-session` |
| So all that CA32N proves of a session from the empty shelf holds | `ShelfRight.still-fine` |
| The new and the old decision agree, with the same proof if it is yes | `Equal.as-before` |
| `same-nat m n` is `m == n` | `Equal.same-nat-is` |

There is no premise in any of them.

## 4. Controls

- **Closed cases:** zero, 10^9 and its two neighbours; a summary that is found again and one that isn't.
- **An order is no equality,** although both are one comparison. 0 is below 1 and isn't 1. A shelf that asks "at most" would hand out a summary that was made for less fuel.
- **Two refused files,** each with an accepted neighbour: "less than" taken for "the same", and a summary for a fuel of 8 found for one of 9.
- **The compiled program:** 1,512 inputs of CA32N's own check, with its shelf and with this one, all equal to its account in Python. Then fuels of 0, 9, 10, 1,000, 10^6, 10^9 − 1, 10^9 and 10^9 + 1, each twice, before and after its neighbour, with results written by hand.

## 5. Time

Median milliseconds of seven interleaved rounds after a warm-up, for a whole process. The start is about 4 ms:

| Fuel | CA32N, the same twice | This step | CA32N, one more the second time | This step | CA32I, a saved place |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 5.0 | 4.6 | 4.4 | 4.7 | 4.4 |
| 10^6 | 18.7 | 4.6 | 18.5 | 4.7 | 18.6 |
| 10^7 | 123.2 | 4.7 | 122.4 | 4.9 | 118.9 |
| 10^8 | 1,128.6 | 4.6 | 1,150.2 | 4.6 | 1,138.7 |
| 10^9 | **11,282.3** | **4.5** | **11,197.9** | **4.9** | **11,338.4** |

- **It is about 11 ns and 32 bytes for each unit.** The bytes are garbage at once.
- **For a usual fuel nothing changes.** Twenty calls with a fuel of 99 take 386.9 and 388.1 ms for one query, and 8.9 and 9.3 for another.
- **Below about 10^5 the comparison doesn't show.**

| Amount due | The capped client | The ordinary search |
| ---: | ---: | ---: |
| 1,000 | 4.8 | 4.6 |
| 10^6 | 251.4 | 4.6 |
| 10^7 | 2,908.6 | 4.8 |

The ordinary search reads such a number only as far as it needs. The client reads all of it, before the solver begins.

[`measured.txt`](../../agda/ca33n/measured.txt) has ranges and allocations, [`recorded.txt`](../../agda/ca33n/recorded.txt) the audit and the counts, and [`raw.csv`](../../agda/ca33n/raw.csv) every sample. Each output was compared, and no request was stopped by the limits of 120 s and 2 GB. I didn't measure live memory.

## 6. What it means

- **A large fuel is a natural thing to give:** it says "as much as you need". So the two equalities can meet a user, though only with fuels far above what these trees need.
- **If CA32N's shelf or CA31I's places are ever used, compare the fuel with `_==_`.** That is one line in each, and the proofs of agreement are here. I propose no shared change in this step.
- **The amount due needs another design:** a number that is kept as such beside its form in the source language. I didn't look into it.

## 7. Limits

- **The first half depends on the form of the generated code** of this version of Agda. It finds functions that take off one, and nothing else that is linear.
- **The second half has one small question for each number.** A walk that begins only with other data wouldn't show there. The judgements of the first half are by reading.
- **The erased proof is a property of the compiler,** not of the theorem. I saw it in the generated code and in the counts.
- The programs were compiled together in one driver, with the sources of the base unchanged.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca33n/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33n/run.py check'`: about eight minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long again, and `run.py table agda/ca33n/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e`: passed.
- `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.60 GHz, nothing else of mine running.
