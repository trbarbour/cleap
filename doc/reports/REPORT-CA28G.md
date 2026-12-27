# Report: step CA28G (powers of two with one recursive result)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28G · Trace [`doc/trace/CA28G.md`](../trace/CA28G.md) · Base `97e32c45` · Sources [`agda/clients/CA28G/`](../../agda/clients/CA28G), [`agda/test/refused/CA28G/`](../../agda/test/refused/CA28G), [`agda/ca28g/`](../../agda/ca28g)

## 1. Answer

**CA24K's number of tuples can now be had for many free names.** CA15B's `twice^ (c + 1)` is written `twice^ c + twice^ c`. That is two calls, in the compiled program as in Agda's checker, so 2^c costs about 2^c additions. With one call, whose result is added to itself, it costs c additions.

| 24 names without a condition, compiled | Time | Allocated |
| --- | ---: | ---: |
| CA24K's count | 226 ms | 537 MB |
| The same count with one recursive result | 3.7 ms, no more than an empty request | 0.2 MB |

For 64 names CA24K's own count was stopped after 10 seconds, and the new one takes 4.1 ms. **The two are proved equal for every exponent** (`same-power`), and CA24K's theorems hold for the new count (`at-most-once`, `complete-once`).

**No new definition was needed.** CA27F's `power-of`, which landed with PR 1028, is the replacement that the brief asks for. This step proves it equal by name, uses it in the count and measures it.

**Recommendation, for Tim to decide:** change CA15B's `twice^` itself, by two lines. I tried it on a copy, and all 29 modules that name `twice^` were accepted without any other change (section 6).

## 2. How it works

| | Definition of the step | Additions, as written |
| --- | --- | --- |
| CA15B's `twice^` | `twice^ (suc c) = twice^ c + twice^ c` | 2^c − 1 |
| CA27F's `power-of` | `power-of (suc c) = double (power-of c)`, with `double n = n + n` | c |

| Module | Content |
| --- | --- |
| `Once` | The part that runs: CA24K's `most-tuples` with `power-of`, and the account of the additions. No proof |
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

| Wrong account | Refused file |
| --- | --- |
| A contradiction is no class | `ContradictionIsOne`: 0, not 1 |
| 2 is added at each step | `TwoIsAdded`: 5, not 4 |
| The two calls are counted as one | `TwoCallsAreOne`: 7, not 3 |

Each has an accepted twin. I also put four faults into copies: 2 added at each step, 0 for the exponent 0, 1 for a contradiction, and the caller's conditions left out. Agda refuses the proofs for each.

## 5. Measured

[`agda/ca28g/run.py`](../../agda/ca28g/run.py) compares 238 requests with Python's powers, up to the exponent 4,096. No large number is in the repository: the files for the checker are made in a temporary directory.

**The generated code has the calls as they are written.** For `power-of` Agda gives GHC one recursive call as the argument of `double`. For `twice^` it gives two calls with the same argument, joined by an addition, and GHC doesn't join them (`recorded.txt` shows both).

| Request | Calls of `power-of` | Calls of `twice^` |
| --- | ---: | ---: |
| The exponent 16 with `power-of` | 17 | 0 |
| The exponent 16 with `twice^` | 0 | 131,071 |
| 16 free names, the new count | 17 | 0 |
| 16 free names, CA24K's | 0 | 131,071 |
| 64 free names, the new count | 65 | 0 |
| 65 names, all equal: the new count, CA24K's | 2, 0 | 0, 3 |
| A contradiction | 0 | 0 |

These counts are taken without GHC's optimisation of the counted functions. The times below are of the optimised program, and they double with each unit of the exponent for `twice^`, so its calls aren't shared there either.

**Compiled,** milliseconds for one request in a new process: median (least to most) of seven rounds after a warm-up, the order mixed.

| Request | One recursive result | `twice^` |
| --- | ---: | ---: |
| Exponent 0 | 3.9 (3.6 to 4.0) | 3.8 (3.7 to 3.9) |
| Exponent 16 | 3.7 (3.5 to 4.0) | 5.4 (5.2 to 5.6) |
| Exponent 20 | 3.8 (3.4 to 4.2) | 20.0 (19.7 to 20.5) |
| Exponent 24 | 3.8 (3.6 to 3.9) | 232.8 (230.8 to 238.3) |
| Exponent 4,096 | 4.7 (4.6 to 4.9) | Not run |
| 16 free names | 3.8 (3.5 to 4.0) | 5.4 (5.0 to 6.0) |
| 20 free names | 3.8 (3.7 to 3.9) | 20.5 (20.2 to 21.5) |
| 24 free names | 3.7 (3.5 to 3.9) | 226.2 (224.5 to 229.3) |
| 64 free names | 4.1 (4.0 to 4.4) | **Stopped after 10 s** |
| 65 names, all equal | 4.2 (4.1 to 4.4) | 4.2 (4.0 to 4.7) |

**Agda's checker,** milliseconds for `agda` to accept one equation with its number, with everything imported checked before. About 1.27 s of each is starting and loading.

| Term | One recursive result | `twice^` |
| --- | ---: | ---: |
| Exponent 12 | 1,267 (1,235 to 1,343) | 1,319 (1,218 to 1,339) |
| Exponent 16 | 1,277 (1,241 to 1,286) | 1,329 (1,251 to 1,363) |
| Exponent 18 | 1,259 (1,240 to 1,323) | **1,492 (1,420 to 1,530)** |
| Exponent 30 | Not run | **Stopped after 10 s** |
| Exponent 4,096 | 1,299 (1,215 to 1,365) | Not run |
| 16 free names | 1,281 (1,242 to 1,312) | 1,330 (1,280 to 1,373) |
| 30 free names | Not run | **Stopped after 10 s** |
| 64 free names | 1,319 (1,262 to 1,405) | Not run |

Up to the exponent 16 the ranges overlap. The live data of the program stays below 0.07 MB in every case. Four processors, with my other jobs paused, and a load of 1.34 and 1.81 before the start. All rounds are in `compiled.csv` and `checker.csv`.

## 6. Changing CA15B itself

```agda
double : Nat → Nat
double n = n + n

twice^ (suc k) = double (twice^ k)
```

`double (twice^ k)` unfolds to `twice^ k + twice^ k`, so proofs that use the old equation still hold by computation. On a private copy:

- All 29 modules under `agda/clients/` that name `twice^` are accepted unchanged, this step's included.
- CA23S's refused file, which uses it, is still refused with the same text.
- The unchanged count of CA24K then gives the number for 64 free names, together with the exponent 4,096, in 10 ms.

I didn't run the whole check with it, since the brief asks for a private replacement and CA15B is shared. If Tim agrees, it is a small change of its own, and `most-tuples-once` is then no longer needed by any caller.

## 7. Limits

- No command that users run was slow because of this. The gain is for callers of CA24K's count with about 20 free classes or more, and for closed proofs about them.
- The number itself has c + 1 bits. An addition of large numbers isn't one step of the machine, but at the exponent 4,096 this doesn't show.
- The classes are found as in CA24K, and that part isn't changed.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=97e32c45029ef6f557a0a1bfd7aba11d6c3c99ad agda/scripts/check.sh` | Passed, all eleven parts, run a few at a time in about 90 minutes beside other work. The three refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca28g/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py check'`, `compiled` and `checker` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the calls. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and Python's powers.
