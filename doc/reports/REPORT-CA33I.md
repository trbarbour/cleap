# Report: step CA33I (one saved plan with several places)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33I · Trace [`doc/trace/CA33I.md`](../trace/CA33I.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33I/`](../../agda/clients/CA33I), [`agda/test/refused/CA33I/`](../../agda/test/refused/CA33I), [`agda/ca33i/`](../../agda/ca33i)

## 1. Answer

**Several places of one request now share one text.** CA32I writes the plan, the fuel and the first decisions with each place. Here they stand once, as a header, and behind them the places. Another process opens the text and goes on from each place: first the selected row itself, then what the search has after it.

**One text says exactly what the single texts say.** For every plan, fuel, list of first decisions and list of places, each place gets the answer that its own CA32I text gets, or the same refusal. This is proved.

**A wrong header or a damaged text is refused as a whole, and a missing place only for itself.** Too few or too many places for the written number, a text that was cut off, and anything behind the last place are malformed. A place that the request doesn't have is a different result, with a type of its own, and its neighbours stand.

**The saving is large against single texts.** For 64 rows of a plan with 32 blocks, the one text has 68,116 symbols and the single ones 1,540,864. Going on from all of them takes 176 ms for five requests, against 3,658 ms.

**Asking for the rows again by their numbers is often faster still,** 65 ms in that case, and it needs no text. That way needs the same keys and row numbers in the new process.

**The first row waits for the whole text.** One row out of 64 takes 139 ms from the shared text and 82 ms from its own single text, because the reader checks all of a text before it uses any of it.

**Recommendation:** where places are stored at all, and several belong to one request, store them together. If the new process knows the keys and numbers, it should select the rows again. The format is private to this study, with a version number of its own. Adopting it is Tim's decision.

## 2. How it works

| Module | Content |
| --- | --- |
| `Whole` | What CA32I does for its text, for any format: one text for each value |
| `Together` | The format, the way back with its refusals, and the text for rows by number |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**What is stored,** in this order: the version, the plan, the fuel, the first decisions, how many places there are, and for each place its choices at the splits and the bits of its row. The parts are CA32I's formats. The version is 2, since CA32I's own texts begin with 1.

**The way back** (`opened`) needs the caller's own plan, fuel and first decisions. The version, the plan and the run are each compared once, in CA32I's order, also if there is no place. Then each place goes through CA31I's `back`.

| Result | When |
| --- | --- |
| `malformed` | The text isn't one that `encode` writes |
| `other-version`, `other-plan`, `other-run` | The header isn't the caller's |
| A list with `nothing` at one position | The request doesn't have that place |

The type of the first four has no case for a missing place, so the two can't be confused.

**Rows by number** (`text-of-rows`) come from CA32T's replies. A number without a row leaves no place behind. The single texts in those replies are never written, since nobody looks at them.

## 3. What is proved

| Statement | Name |
| --- | --- |
| Decode after encode gives the same value, and an accepted text is the only text of its value | `decoded`, `only-its-text` |
| What was cut off or continued is refused | `cut-off`, `continued` |
| **One text gives for each place what its CA32I text gives,** accepted or refused, and for every header | `together-as-alone` |
| Another version or plan is refused whatever the places are, also with none | `another-version`, `another-plan` |
| The own places come back, each as CA31I's `back` has it | `own` |
| **Whatever text is accepted, each state in it is one that the search comes by,** and goes on as the search | `reachable` |
| **Rows by number come back in their order,** each with its own result first and then the search's later results | `rows-come-back` |
| A single text is never opened here, and a text of this version is never restored by CA32I's reader | `two-kinds`, `no-single`, `no-several` |

`together-as-alone` is about texts with this version and any plan, fuel and decisions in the header. So another run is refused for each place just when CA32I refuses it.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Two places of a plan with a split | Text and later answers by hand | `by-hand`, `goes-on` |
| Four row numbers, one without a row and one twice, keys in another order than the plan's | Three places, each row first and then its suffix | `by-number` |
| The number of places one too small or too large, or a place missing at the end | `malformed` | `counts` |
| A zero in front, or one more end sign | The same numbers, but refused | `spelled-otherwise` |
| **Another plan with the same first row** | `other-plan`, also without a place | `other-headers` |
| **A row that isn't there, between two that are** | Only that place is missing | `one-missing` |
| One bit changed, and it is another right place | Accepted | `another-place` |
| Each reader gets the other's text | Refused | `other-kind` |

| Wrong account | Refused file |
| --- | --- |
| Two places behind the number 1, read as the first one | `CountTooSmall` |
| The places of one plan for another | `OtherHeader` |
| A missing place as a fault of the whole text | `MissingIsNoFault` |
| "No such place" as a reason against a whole text | `NoSuchReason` |

I also planted ten faults in copies of `Whole` and `Together`, such as leaving out one comparison, comparing the fuel alone, or stopping at the first number without a row. Agda refused all ten.

## 5. Compiled

[`agda/ca33i/run.py`](../../agda/ca33i/run.py) has its own writer and strict reader of the format in Python.

**12,000 requests agree.** One process writes the text for rows by number, equal to the account's text symbol by symbol, and also the single texts. New processes go on from the one text, from the single texts, and by the numbers again. All give the account's answers and status for 11,874 rows, 6,330 of them behind a split. 6,730 texts have no place, and 2,349 have one place twice.

**141,945 changed texts agree** in what is accepted or refused, and why:

| Change to a text | Result |
| --- | --- |
| Cut off, or something behind it | All 24,000 malformed |
| Another number of places, or a place left out and the number kept | All 22,540 malformed |
| A place left out, and the number too | All 5,270 accepted, with the other places |
| Another version, fuel, first decision or plan | All 48,000 refused as such |
| The last bit of one row changed | 1,378 accepted as another place, and 3,025 with that place missing |
| The place of another answer | All 2,858 accepted, and rightly continued |
| One symbol changed inside | 10,219 malformed, 379 other plan, 157 other run, 81 other version, 38 accepted, 31 of them with a place missing |
| One symbol more inside | 11,650 malformed, 350 refused for the header |
| A single text of CA32I | All 12,000 malformed |

CA32I's reader refuses all 12,000 texts of this step too.

**Size and work for one request.** All ways use the same rows and ask for four answers from each. The program's counts show that the solver starts and the steps to a next row are the same for the shared and the single texts. What differs is the reading:

| Case | Symbols, one text | Symbols, single texts | Digits read, one text | Digits read, single texts | Plans compared |
| --- | ---: | ---: | ---: | ---: | --- |
| one block of 14 names, 64 rows | 4,200 | 135,552 | 3,203 | 69,666 | 1 against 64 |
| 33 blocks in a chain, 64 rows | 36,367 | 974,434 | 25,803 | 498,049 | 1 against 64 |
| 32 blocks in a tree, 1 row | 24,078 | 24,076 | 23,896 | 23,895 | 1 against 1 |
| 32 blocks in a tree, 16 rows | 34,564 | 385,216 | 29,177 | 205,725 | 1 against 16 |
| 32 blocks in a tree, 64 rows | 68,116 | 1,540,864 | 46,073 | 787,581 | 1 against 64 |

**Time.** Milliseconds for five equal requests in one new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.8 (3.4 to 4.6).

| Case | From one text | From single texts | By number again | First row: one text | First row: its single text | First row: by number |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| one block of 14 names, 1 row | 11.1 (10.0 to 11.6) | 10.8 (9.8 to 14.2) | 9.7 (7.8 to 10.2) | 10.7 (8.9 to 11.0) | 10.8 (10.5 to 11.3) | 10.1 (8.3 to 11.2) |
| one block of 14 names, 64 rows | 21.4 (19.5 to 25.5) | 266.8 (229.8 to 271.6) | 23.2 (20.5 to 24.8) | 14.0 (13.4 to 14.6) | 10.9 (9.8 to 12.3) | 9.4 (8.8 to 11.0) |
| 33 blocks in a chain, 1 row | 51.5 (43.0 to 53.4) | 50.4 (48.2 to 64.7) | 55.8 (54.2 to 59.8) | 49.5 (41.1 to 52.6) | 51.4 (49.7 to 52.9) | 55.8 (52.2 to 57.3) |
| 33 blocks in a chain, 64 rows | 115.1 (107.3 to 119.2) | 2,170.7 (1,993.3 to 2,260.4) | 86.7 (71.2 to 89.7) | 81.3 (76.5 to 83.8) | 50.5 (48.4 to 52.1) | 56.4 (52.0 to 58.5) |
| 32 blocks in a tree, 1 row | 80.8 (71.0 to 83.3) | 80.0 (68.0 to 81.1) | 41.1 (34.1 to 42.2) | 77.3 (68.6 to 81.3) | 80.9 (67.0 to 94.0) | 40.0 (39.0 to 43.2) |
| 32 blocks in a tree, 16 rows | 106.4 (99.7 to 118.9) | 835.7 (802.9 to 970.4) | 48.0 (42.4 to 65.5) | 91.7 (87.9 to 107.2) | 77.7 (74.2 to 81.8) | 40.9 (34.2 to 47.6) |
| 32 blocks in a tree, 64 rows | 176.0 (162.5 to 185.7) | 3,658.3 (3,482.3 to 3,887.5) | 64.9 (60.4 to 84.5) | 138.9 (126.6 to 148.9) | 82.5 (71.1 to 87.6) | 39.7 (35.3 to 41.6) |

**What this says:**

- **With one row nothing changes.** The two texts differ by two symbols, the number of places.
- **Each further row costs little.** In the tree, 64 rows take about twice the time of one, where single texts take 46 times as long.
- **Selecting again wins in the tree at every size, and in the chain with 64 rows.** It solves all blocks again, and that still costs less than reading the text. For the plain block, and for one or 16 rows of the chain, the two are close.
- **Writing is cheaper too:** 84 ms for the 64 rows of the tree, against 1,078 ms for their single texts.
- **Live data** for the same case is 3.3 MB at most with the one text and 45 MB with the single ones.

Four processors, a load of 0.94 before the start. Only file editing went on beside it. An earlier run was stopped and thrown away, because I had started an Agda check beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- As in CA32I, a text is no evidence of what anybody has read. The place of any other row is just as good.
- All places in a text have the same plan, fuel and first decisions.
- The reader looks at the whole text before the first row. Reading the first place alone would need a format whose parts can be checked on their own.
- Results are lists of bits of the row, as in CA32I's plan language.
- The largest text has 64 places. Names have up to 74 bits, and plans up to 33 blocks.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh` | Passed for every part that reaches this step: `modules`, `studies8` with the files of CA33I, `clients`, `generator`, `collision`, `routes` and `roots`, and also `studies1` and `studies2`. This was on the base with CA33I, CA33J and CA33G together. The parts `studies3` to `studies7` have landed files only, which this step does not change, and are left to CI |
| `agda/caf2/run.sh roots` with the four modules named in `agda/ca33i/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33i/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** sizes and counts. **Measured:** the times. **Trusted for section 5 only:** the parts of the program that split a line and print, Agda's compiler, GHC and the Python account.
