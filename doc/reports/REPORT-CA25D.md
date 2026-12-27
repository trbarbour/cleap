# Report: step CA25D (a stopped block counted from the solver's store)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25D · Trace [`doc/trace/CA25D.md`](../trace/CA25D.md) · Base `a5558f9c` · Sources [`agda/clients/CA25D/`](../../agda/clients/CA25D), [`agda/test/refused/CA25D/`](../../agda/test/refused/CA25D), [`agda/ca25d/`](../../agda/ca25d)

## 1. Answer

**The review's formula holds, and it gives the exact number of winners of every covered block before any of its draws is paid.** It is 2^c · w, or 0 if the conditions contradict each other (`block-wins`):

- c is the number of positions that CA13H's store leaves open. That is one for each free component of the guards, the repeated keys and the earlier decisions.
- w is CA23F's factor: 2 to the number of requested keys that are still open and that the block doesn't draw.

**The store is made once, and no solution is listed.** A block of 65 free keys counts 36,893,488,147,419,103,232 winners in about 1.3 ms.

**In a plan only stopped splits are left uncertain.** With fuel for its splits the bounds are the final number, however many draws its blocks have (`splits-paid`). The search's status stays separate, and is still "cut" there.

## 2. How it works

CA19B tells the solver of earlier decisions and repeated keys. CA13H's store then defines each position by older ones, or leaves it open. A walk over the store counts the open ones.

| Item | CA23F | Here |
| --- | --- | --- |
| Finished block | Length of the list of its solutions, times w | **2^c · w** |
| Stopped block, some row passes | w to W | **2^c · w** |
| Stopped block, no row passes | 0 | 0 |
| Stopped split | 0 to W | 0 to W |

W is the number of assignments that agree with the item's decisions. A contradiction and "no open position" are different answers: 0 solutions and 1.

| Module | Content |
| --- | --- |
| `Direct` | The part that runs: `free`, `classes`, `winners`, `interval`, `starts`. No proof |
| `Exact` | The theorems of section 3 |
| `Controls` | Closed cases, and wrong accounts |
| `Program` | What the compiled comparison prints. Not in the verified core |

The definitions are the landed ones: CA15A's `store`, CA19B's `told` and `solved`, CA23F's `per-row` and `final`. `final` is a table of all assignments, with no fuel and no search in it.

## 3. What is proved

For every number of positions, all keys, earlier decisions and guards of the language. No request is needed:

| Statement | Name |
| --- | --- |
| **The length of `solved` is 2^c, or 0 for a contradiction** | `counts` |
| CA13H's number of models of a store is 2 to its open positions | `models-free` |

If the request names the plan's open keys, for every plan, fuel and earlier decisions:

| Statement | Name |
| --- | --- |
| **A block's final number of winners is 2^c · w** | `block-wins` |
| The final number lies between the bounds | `sound` |
| More fuel never widens them | `refines` |
| They lie inside CA23F's | `sharper` |
| **Fuel for the longest way through the splits makes them the final number** | `splits-paid` |
| Bounds that meet are the final number | `known` |

The status is that of the bounded search, without a request (`search-state`).

## 4. Controls

Request x, y, z. Nothing is paid. Each number is also checked against the table of assignments.

| Draws | Guards | Classes | Winners | Name |
| --- | --- | ---: | ---: | --- |
| x, y, z | None | 3 | 8 | `components` |
| x, y, z | x = y | 2 | 4 | `components` |
| x, y, z | x ≠ y, y ≠ z | 1 | 2 | `components` |
| x, y, z | **x ≠ y, y ≠ z, z ≠ x** | Contradiction | 0 | `cycles` |
| Four keys, all requested | A cycle of four disequalities | 1 | 2 | `cycles` |
| x, y, z | x is true, x = y, y = z | 0 | 1 | `fixed` |
| **x, x** | None | 1 | 8 | `repeated` |
| x, x | The positions differ | Contradiction | 0 | `repeated` |
| x, y; x was decided | None | 1 | 4 | `decided-key` |
| x, y; x was decided | x = y | 0 | 2 | `decided-key` |
| None | None | 0 | 8 | `nowhere` |
| None | true = false | Contradiction | 0 | `nowhere` |
| x, y | x = y; z is requested as well | 1 | 4 | `outside` |
| x, y | None; **y isn't requested** | 2 | 4, but 2 is right | `unnamed` |

For the block x, y with x = y, CA23F says 2 to 8, 2 to 8 and 4 to 4 at 0, 1 and 2 units. Here it is 4 to 4 each time (`against`), and the search is still cut (`still-cut`). A stopped split over two blocks stays at 0 to 8 (`at-split`).

| Wrong account | Refused file |
| --- | --- |
| A contradiction counts one solution | `ContradictionCounted`: 0, not 1 |
| Each position is a class | `PositionsCounted`: 1, not 2 |
| Requested keys outside the block don't matter | `OutsideForgotten`: 4, not 2 |
| A stopped split is counted from its sides | `SplitCounted`: 0, not 6 |

Each has an accepted twin. I also put seven faults into copies of `Direct`: a contradiction as one, defined positions counted as free, the keys not told, the decisions not told, w taken before the block, 0 for a stopped split, and one side of a split taken twice. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca25d/run.py`](../../agda/ca25d/run.py) compares the program with an account in Python that tries every assignment. **23,952 requests agree** in the bounds, the status and the solver starts, 1,500 of them single blocks with many repeated keys and up to seven guards. Fuel stops 5,134 requests. The count gives one number for 3,394 of these, and CA23F for 1,286.

**What one request enters,** by GHC's own counting. The count has nothing paid. The list is CA23F's program with all draws paid. Both give the same number.

| Guards | Keys | Way | Starts | Lists of solutions | Rows | Steps along the store |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| None | 13 | **Count** | 1 | 0 | 0 | 0 |
| | 13 | List | 1 | 1 | 8,191 | 0 |
| | 65 | **Count** | 1 | 0 | 0 | 0 |
| Each bit differs from the next | 13 | Count | 1 | 0 | 0 | 78 |
| | 13 | List | 1 | 1 | 25 | 78 |
| | 65 | Count | 1 | 0 | 0 | 2,080 |
| The same, closed to an odd cycle | 65 | Count | 1 | 0 | 0 | 2,145 |

A row is counted once for each bit after which it is extended. **The solver is started once for each block that is reached, and the count never asks for the list.**

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds. A process without a request takes 3.38 (3.11 to 3.45).

| Guards | Keys | Count | List | Allocated: count, list |
| --- | ---: | ---: | ---: | ---: |
| None | 9 | 3.48 (3.25 to 3.69) | 3.80 (3.76 to 3.91) | 0.26 MB, 1.36 MB |
| | 13 | 3.68 (3.31 to 3.82) | 7.28 (7.15 to 7.63) | 0.36 MB, 18.4 MB |
| | 33 | 4.55 (4.42 to 4.79) | Not run | 1.1 MB |
| | 65 | 10.10 (9.98 to 10.22) | Not run | 3.2 MB |
| Each bit differs from the next | 13 | 3.70 (3.59 to 3.96) | 3.82 (3.53 to 4.06) | 0.81 MB, 0.84 MB |
| | 65 | 15.00 (14.97 to 15.11) | Not run | 26.8 MB |

With few solutions the two ways cost the same, because the store is most of the work. The list needs about 4 times the allocation for each two more free keys, and at 65 it would have 2^65 rows. The live data of the count stays below 0.15 MB (`times.txt`, all rounds in `raw.csv`). Four processors, with nothing else of mine running, and a load of 0.94 before the start.

## 6. Limits

- **The request must name the block's open keys**, as in CA23F. Otherwise the number is too high.
- **A stopped split stays at 0 to W.** To look into its sides would be work that fuel hasn't paid for.
- The guards are those of CA14C: equalities and disequalities of bits. With a disjunction the number of solutions needn't be a power of two.
- The store itself takes a quadratic number of steps in the width of a chain, and repeated keys are looked for in all pairs. Both are the landed solver's work.
- The numbers say nothing about which rows win, and don't end the search.

**Recommendation:** use the count instead of CA23F's question wherever a caller wants numbers for a covered plan. It costs the same single start and is exact. Nothing is changed in the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh` | Passed, all eight parts, in about 90 minutes beside another whole check. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca25d/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca25d/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
