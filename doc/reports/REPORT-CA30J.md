# Report: step CA30J (a stopped question goes on only as itself)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30J · Trace [`doc/trace/CA30J.md`](../trace/CA30J.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30J/`](../../agda/clients/CA30J), [`agda/test/refused/CA30J/`](../../agda/test/refused/CA30J), [`agda/ca30j/`](../../agda/ca30j)

## 1. Answer

**A saved "at least t rows?" reply can now be continued only as the question that it answers.** The question is one value: plan, decisions, fuel, target, order and requested keys. It is in the type of the saved reply, so Agda refuses a mix-up before the program runs. For questions that arrive as data, a ticket keeps the code of its question, and a demand with another code gets nothing.

**This is needed: equal bounds are no evidence.** Two questions can differ in the plan, the decisions or the order alone, stand at the same bounds, and still get a wrong verdict or wrong bounds from each other's reply. For the fuel the replies can be equal and the search's status wrong. Section 4 has a case for each.

**Units in any number of parts are one demand,** with the same verdict, units left and pieces. **A decisive reply survives every further part,** and all further units are handed back.

**The check is cheap for a few parts and shows with many.** It compares the two codes once for each demand. With 255 demands of one unit it takes 29 ms of 40 for five requests. With two parts it can't be seen.

**Against exact counting nothing has changed since CA29J:** early targets are cheaper (11 ms against 133), late ones cost up to 1.9 times as much.

**Recommendation:** use `Saved` wherever a reply of CA29J is kept, and a ticket where the question comes from outside. CA29J itself needs no change.

## 2. How it works

| Module | Content |
| --- | --- |
| `Tied` | Questions, saved replies, codes and tickets. The only proof in it is the evidence inside a saved reply |
| `Exact` | The theorems |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

A saved reply has all units granted so far, CA29J's reply, and the evidence that this reply is the one of a single demand with those units. `more` adds units with CA29J's `go-on` and extends the evidence with CA29J's `resumed`. No other step makes a saved reply without that evidence.

**Why codes.** A plan has functions in it, and so has an order, so two questions can't be compared by a program. Their codes are lists of numbers and can. A question is a function of its code (`means`), so equal codes give equal questions. Two codes for one question count as different, which only refuses too much.

## 3. What is proved

For all questions, units and parts.

| Statement | Name |
| --- | --- |
| **Any parts are one demand** with their sum: verdict, units left and pieces | `split-credit` |
| Two saved replies of one question with equally many units are equal | `one-reply` |
| **The verdict is right about the final number of winners.** The request must name the keys that the plan asks for, as in CA25D | `truthful` |
| **A decisive reply survives:** verdict and pieces stay, and each further unit is handed back, for one part or many | `survives`, `survives-all` |
| Pieces and units left add up to the first pieces and the units granted | `all-accounted` |
| The status is the bounded search's | `status-is` |
| **At the desk, another code is refused,** whatever the reply on the ticket is | `refuses`, `no-crossing` |
| The own code goes on, and two demands for it reply as one does | `goes-on`, `at-the-desk` |
| A granted demand is answered for the question that the demanded code means | `granted-right`, `its-question` |

## 4. Controls

Each row has two questions that differ in one part. The first one's reply goes on as the second one, by CA29J's own continuation.

| Differs | Bounds of both before | Crossed | Right | Name |
| --- | --- | --- | --- | --- |
| Plan, t = 8 | 0 to 8 | No | Yes, all 8 win | `other-plan` |
| One decision, t = 1 | 0 to 4 | No | Yes, 4 win | `other-decisions` |
| Fuel 0 and 3 | 7 to 7, the same reply | Status cut | Status exhausted | `other-fuel` |
| Order, t = 8 | 2 to 8 | Not decided, 4 to 8 | No, 3 to 7 | `other-order` |
| Target 7 and 4, two units | 6 to 8 against 4 to 8 | Yes, 0 units left | Yes, 1 unit left | `other-target` |

**The target is the mildest of them.** At equal bounds I found no wrong reply for it, neither by hand nor among 690 compiled pairs. If the first question has gone further, the verdict is still right, but the units left are not those of one demand. The brief asks for the target to be tied, and it is.

| Wrong account | Refused file |
| --- | --- |
| The reply of another plan, decision, fuel, target or order is saved as this question's | `OtherPlan`, `OtherDecisions`, `OtherFuel`, `OtherTarget`, `OtherOrder` |
| Equal bounds are enough, with the types taken away | `EqualBounds`; accepted for the same question |

I also put nine faults into copies of `Tied`. Agda refuses each: another code is served, codes are compared up to the shorter one, their first numbers aren't compared, units of the first part are lost, a second part begins anew, the target or the order is another one when going on, and a demand leaves out the fuel or the decisions.

## 5. Compiled

[`agda/ca30j/run.py`](../../agda/ca30j/run.py) compares the program with CA29J's account in Python, which tries every row. **4,257 demands after an earlier one agree** in verdict or bounds, units left, status, counted blocks and closed splits: from a ticket, in one demand, and in single units with and without a ticket. The program refuses exactly the pairs of different questions.

The last two columns say what would happen if equal bounds were enough.

| Differs | Pairs | Refused | At equal bounds | Then a wrong reply | With a wrong verdict or bounds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nothing | 696 | 0 | 696 | 0 | 0 |
| Plan | 699 | 699 | 357 | 30 | 22 |
| Decisions | 697 | 697 | 411 | 22 | 4 |
| Fuel | 701 | 701 | 602 | 51 | 13 |
| Target | 700 | 700 | 690 | 0 | 0 |
| Order | 764 | 764 | 742 | 34 | 10 |

Random plans hardly ever show the harm of another order. All 34 come from 64 pairs that I made from the plan in `other-order`.

**Work,** by GHC's own counting. The full plan has 255 splits and a code of 2,316 numbers, the deep one 64 splits and 649:

| Plan and target | Way | Steps over codes | Starts of the solver | Bounds added |
| --- | --- | ---: | ---: | ---: |
| Full, 1 row (early) | One demand | 0 | 2 | 45 |
| | Two parts | 2,317 | 2 | 54 |
| | Single units, with a ticket | 590,835 | 2 | 2,304 |
| | All units, then the verdict | 0 | 256 | 256 |
| Full, 256 of 256 (late) | One demand | 0 | 256 | 32,896 |
| | Two parts | 2,317 | 256 | 33,024 |
| | Single units, with a ticket | 590,835 | 256 | 65,536 |
| | All units, then the verdict | 0 | 256 | 256 |

No part starts the solver again. Each new part adds the bounds once more before it goes on.

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.78 (3.66 to 4.15). A request has two codes, and reading them is in all times.

| Plan and target | One demand | Two parts | Single units, ticket | Single units, CA29J | All units, exact |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full, 1 row (early) | **11.16 (10.85 to 11.37)** | 11.16 (10.94 to 11.57) | 39.87 (39.26 to 40.48) | 10.85 (10.71 to 11.18) | 17.61 (17.17 to 18.74) |
| Full, 512 rows (early) | **11.12 (10.68 to 11.50)** | 11.54 (11.17 to 11.75) | 39.97 (39.22 to 42.90) | 10.98 (10.68 to 11.36) | 17.36 (17.20 to 18.01) |
| Full, 128 (half way) | 15.59 (15.32 to 16.04) | 16.13 (15.92 to 16.42) | 48.41 (48.09 to 50.30) | 18.82 (18.34 to 19.25) | 17.22 (17.12 to 18.50) |
| Full, 256 (late) | 24.09 (23.68 to 24.65) | 24.99 (24.75 to 25.39) | 59.08 (58.12 to 60.36) | 28.97 (28.23 to 29.42) | **17.41 (17.17 to 17.71)** |
| Full, 257 (late) | 24.30 (23.90 to 24.68) | 25.01 (24.72 to 26.19) | 59.04 (58.62 to 59.35) | 28.87 (28.43 to 29.71) | **17.32 (16.96 to 18.34)** |
| Deep, a quarter (early) | **10.80 (10.62 to 11.10)** | 11.08 (10.39 to 11.34) | 13.02 (12.92 to 13.40) | 11.07 (10.73 to 11.29) | 133.12 (132.56 to 134.44) |
| Deep, one more than win (late) | 245.65 (245.02 to 247.15) | 247.24 (246.25 to 249.15) | 237.95 (236.73 to 238.90) | 241.23 (240.28 to 241.65) | **133.26 (132.68 to 134.46)** |

**Memory.** The evidence is never looked at, and the program still keeps a promise for it. It doesn't show: for the full plan and a late target the most live data that a collection saw is 0.39 MB in single units with a ticket and 0.27 without, and 0.20 against 0.23 for the deep one. This is what GHC's `-t` reports, and it depends on when a collection runs. Four processors. Checks of mine were stopped for the timing, so the load of 3.40 before the start is what they had left behind.

**The sample file.** Plans and targets have commas in their names, such as "a full plan, 255 splits". After writing `raw.csv` the program reads it again with a CSV reader. It stops unless each line has five fields, all samples are the same as before, and some field does have a comma. The header of CA29J's file, which had one name too few, is corrected along with CA30I.

## 6. Limits

- A ticket lives in one process. Nothing here stores it, and a stored one would need its own check of the pieces.
- The code of a question must be given by the caller's reader. `means` says what it means, so a reader that maps two different requests to one code would defeat the check. The program uses the whole request as its code.
- A caller can still use CA29J's `go-on` with a bare reply. That is how the controls show the harm.
- Changing the target on purpose, which CA29J allows, needs a new question here and starts from the plan.
- A decisive reply is for the plan as it is. No plan changes here.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh` | Passed, all twelve parts, in one tree with the files of CA30G and CA30I, which share nothing with these. The parts were run separately on one machine, up to three at a time |
| `agda/caf2/run.sh roots $(cat agda/ca30j/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30j/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
