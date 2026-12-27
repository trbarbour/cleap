# Report: step CA28G (powers of two with one recursive result)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28G · Trace [`doc/trace/CA28G.md`](../trace/CA28G.md) · Base `97e32c45` · Sources [`agda/clients/CA28G/`](../../agda/clients/CA28G), [`agda/test/refused/CA28G/`](../../agda/test/refused/CA28G), [`agda/ca28g/`](../../agda/ca28g)

## 1. Answer

**CA24K's number of tuples can now be had for many free names.** CA15B's `twice^ (c + 1)` was written `twice^ c + twice^ c`. That is two calls, in the compiled program as in Agda's checker, so 2^c costs about 2^c additions. With one call, whose result is added to itself, it costs c additions.

| 24 names without a condition, compiled | Time | Allocated |
| --- | ---: | ---: |
| The count with two calls, as it was | 226 ms | 537 MB |
| With one recursive result | 3.7 ms, about what the exponent 0 takes | 0.2 MB |
| CA24K's own, since the change of CA15B | 3.6 ms | 0.2 MB |

For 64 names the count with two calls was stopped after 10 seconds, and the others take 4 ms. **The two powers are proved equal for every exponent** (`same-power`), and CA24K's theorems hold for the new count (`at-most-once`, `complete-once`).

**No new definition was needed.** CA27F's `power-of`, which landed with PR 1028, is the replacement that the brief asks for. This step proves it equal by name, uses it in the count and measures it.

**The shared definition is changed too.** This step first left CA15B as it was (PR 1141). A second change then gave `twice^` itself one call, on the coordinator's decision, so every caller has the gain (section 6). The former definition is kept in `CA28G.Before`, for the comparison only.

## 2. How it works

| | Definition of the step | Additions, as written |
| --- | --- | --- |
| `two-calls^`, CA15B's former `twice^` | `two-calls^ (suc c) = two-calls^ c + two-calls^ c` | 2^c − 1 |
| CA27F's `power-of` | `power-of (suc c) = double (power-of c)`, with `double n = n + n` | c |
| CA15B's `twice^` now | `twice^ (suc c) = double (twice^ c)` | c |

| Module | Content |
| --- | --- |
| `Once` | The part that runs: CA24K's `most-tuples` with `power-of`, and the account of the additions. No proof |
| `Before` | The power and the count as they were, for the comparison |
| `Exact` | The theorems of section 3 |
| `Controls` | Closed cases, and wrong powers |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The two powers agree for every exponent** | `same-power` |
| They agree for a contradiction too | `same-answer` |
| CA24K's number is the same for all common bits, names, selections and conditions | `same-number` |
| No search shows more tuples than the new count says | `at-most-once` |
| A search that shows as many shows every tuple that the conditions allow | `complete-once` |
| The former power and count give the same numbers | `same-before`, `same-number-before` |
| The additions as written: c, and 2^c − 1 | `once-each`, `as-many-as-the-number` |

The last line is about the definitions as they are written. That the compiled program and the checker behave so is observed in section 5.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Exponents 0, 1 and 10 | 1, 2, 1,024 | `small` |
| No class: nothing is selected, or both names are fixed | 1 | `no-class` |
| **A contradiction** | 0 | `contradictory` |
| Two names free, equal, or the same one twice | 4, 2, 2 | `some-classes` |
| **64 names without a condition** | 2^32 · 2^32 | `unconstrained` |
| 64 names, all equal | 2 | `unconstrained` |
| Exponent 1,000 | 2^500 · 2^500 | `large` |
| CA15B's exponent 1,000 and CA24K's count of 64 names, now | The same products | `shared-too` |

| Wrong account | Refused file |
| --- | --- |
| A contradiction is no class | `ContradictionIsOne`: 0, not 1 |
| 2 is added at each step | `TwoIsAdded`: 5, not 4 |
| The two calls are counted as one | `TwoCallsAreOne`: 7, not 3 |

Each has an accepted twin. I also put four faults into copies: 2 added at each step, 0 for the exponent 0, 1 for a contradiction, and the caller's conditions left out. Agda refuses the proofs for each.

## 5. Measured

[`agda/ca28g/run.py`](../../agda/ca28g/run.py) compares 307 requests with Python's powers, up to the exponent 4,096. No large number is in the repository: the files for the checker are made in a temporary directory.

**The generated code has the calls as they are written.** For `power-of` Agda gives GHC one recursive call as the argument of `double`. `twice^` has the same form now. For the former definition it gives two calls with the same argument, joined by an addition, and GHC doesn't join them (`recorded.txt` shows all three).

| Request | One call: `power-of` | One call: `twice^` now | Two calls |
| --- | ---: | ---: | ---: |
| The exponent 16 with each | 17 | 17 | 131,071 |
| 16 free names: the new count, CA24K's, the former one | 17 | 17 | 131,071 |
| 64 free names: the new count, CA24K's | 65 | 65 | Not run |
| 65 names, all equal: the new count, the former one | 2 | Not run | 3 |
| A contradiction | 0 | Not run | Not run |

These counts are taken without GHC's optimisation of the counted functions. The times below are of the optimised program, and they double with each unit of the exponent for the definition with two calls, so they aren't shared there either.

**Compiled,** milliseconds for one request in a new process: median (least to most) of seven rounds after a warm-up, the order mixed.

| Request | One recursive result | CA15B and CA24K now | Two calls |
| --- | ---: | ---: | ---: |
| Exponent 0 | 3.4 (3.3 to 4.1) | Not run | 3.6 (3.3 to 3.9) |
| Exponent 16 | 3.6 (3.3 to 3.9) | Not run | 5.0 (4.8 to 5.5) |
| Exponent 20 | 3.4 (3.3 to 3.6) | Not run | 19.8 (19.6 to 20.0) |
| Exponent 24 | 3.5 (3.3 to 3.8) | 3.5 (3.2 to 3.7) | 236.3 (234.6 to 237.8) |
| Exponent 4,096 | 4.2 (4.1 to 4.8) | 4.2 (4.1 to 4.6) | Not run |
| 16 free names | 3.5 (3.2 to 3.8) | Not run | 5.1 (5.0 to 5.3) |
| 20 free names | 3.6 (3.5 to 3.7) | Not run | 19.9 (19.6 to 20.2) |
| 24 free names | 3.7 (3.6 to 4.1) | 3.6 (3.3 to 3.7) | 226.0 (224.0 to 232.4) |
| 64 free names | 3.9 (3.8 to 4.4) | 4.0 (3.7 to 4.4) | **Stopped after 10 s** |
| 65 names, all equal | 4.0 (3.8 to 4.2) | Not run | 3.8 (3.7 to 4.0) |

**Agda's checker,** milliseconds for `agda` to accept one equation with its number, with everything imported checked before. About 1.3 s of each is starting and loading.

| Term | One recursive result | CA15B and CA24K now | Two calls |
| --- | ---: | ---: | ---: |
| Exponent 12 | 1,331 (1,250 to 1,440) | Not run | 1,292 (1,264 to 1,389) |
| Exponent 16 | 1,314 (1,308 to 1,392) | Not run | 1,342 (1,310 to 1,446) |
| Exponent 18 | 1,302 (1,270 to 1,386) | Not run | **1,521 (1,470 to 1,612)** |
| Exponent 30 | Not run | Not run | **Stopped after 10 s** |
| Exponent 4,096 | 1,326 (1,265 to 1,352) | 1,301 (1,251 to 1,401) | Not run |
| 16 free names | 1,337 (1,283 to 1,380) | Not run | 1,347 (1,312 to 1,443) |
| 30 free names | Not run | Not run | **Stopped after 10 s** |
| 64 free names | 1,380 (1,321 to 1,440) | 1,391 (1,257 to 1,411) | Not run |

Up to the exponent 16 the ranges overlap. The live data of the program stays below 0.07 MB in every case. Four processors, with nothing else of mine running, and a load of 1.06 and 0.88 before the start. All rounds are in `compiled.csv` and `checker.csv`.

## 6. The change of CA15B

```agda
double : Nat → Nat
double n = n + n

twice^ (suc k) = double (twice^ k)
```

`double (twice^ k)` unfolds to `twice^ k + twice^ k`, so proofs that use the old equation still hold by computation. The type is the same, and `double` is private to CA15B. **No other shared module, proof or refused file had to change.** Outside CA28G, the 26 other files with `twice^` in them were left as they are.

CA24K's `most-tuples` therefore gives the number for 64 free names itself, and a caller doesn't need `most-tuples-once`. That one stays as this step's study.

## 7. Limits

- No command that users run was slow because of this. The gain is for callers of CA24K's count with about 20 free classes or more, and for closed proofs about them.
- The number itself has c + 1 bits. An addition of large numbers isn't one step of the machine, but at the exponent 4,096 this doesn't show.
- The classes are found as in CA24K, and that part isn't changed.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=bb8bc9c925daff117bb503269861570213faa7c0 agda/scripts/check.sh`, with the change of CA15B | Passed, all eleven parts, run a few at a time in about 65 minutes. The three refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca28g/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py check'`, `compiled` and `checker` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the calls. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and Python's powers.
