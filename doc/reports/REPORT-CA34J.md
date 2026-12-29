# Report: step CA34J (an owner of one current session)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34J · Trace [`doc/trace/CA34J.md`](../trace/CA34J.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34J/`](../../agda/clients/CA34J), [`agda/test/refused/CA34J/`](../../agda/test/refused/CA34J), [`agda/ca34j/`](../../agda/ca34j)

## 1. Answer

**A command that is delivered twice now counts once.** An owner holds one CA33J session. Every command names a handle, and each accepted answer gives the next handle. The handle of an accepted command is used up for good, whatever else is delivered in between. This is proved for every question, step, owner and list of commands.

**A refused command changes nothing at all.** The owner afterwards is equal to the owner before. So a failed opening behind a pause grants no unit, and the same handle still opens with the right code.

**The accepted commands are one history of CA33J,** with its replies and its end. Each accepted demand adds its units once.

**This needs somebody who gives each command to the newest owner.** In Agda an owner is a value. Whoever still has an earlier one can use its handle again, and that demand is accepted too. It is proved that this always works, so no check inside the owner can prevent it. A program with several senders has to keep the owner in one place and serve one command at a time.

**The price is small:** about 0.1 µs for each demand, 10.2 ms instead of 8.8 for 16,384 demands in a process of their own, and no more live data. The solver's work is the same.

**Memory grows with the demands, as in CA33J, and one small change stops that.** The sum of the units granted is worked out only when somebody looks, so each demand of a unit left about 30 bytes. A step that works the sum out keeps the live data at 265 kB for 1,024, 4,096 and 16,384 demands, and takes no longer. CA33J's report said that its live data stays level. That was wrong, and PR 1443 corrects it.

**Recommendation:** use the owner where commands can be repeated, late or from several senders. A single caller who goes on from each reply needs only CA33J's session. This stays a study; the shared client is unchanged.

## 2. How it works

| Module | Content |
| --- | --- |
| `Owner` | Handles, commands, the owner, a list of commands, and clients who see each answer |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**A handle** is the number of the owner's desk and the owner's turn. The turn is how many commands were accepted so far. So only one handle is good at any time.

**An owner** has its desk's number, its turn, and one of three things: a ticket that waits, an open session, or nothing after closing. A new one has a waiting ticket at turn 0, so the first command that can be accepted is an opening or a closing.

| Command | Accepted if the handle is the current one and | Refused otherwise as |
| --- | --- | --- |
| Open for a code | The ticket waits and has this code | `another-question`, `open-already` |
| Demand units | The session is open | `not-open` |
| Pause | The session is open | `not-open` |
| Close | It isn't closed yet | |

With any other handle the reason is `not-current`, and after closing it is always `over`.

**The code is compared only at an opening,** as in CA33J. The other commands compare two numbers.

## 3. What is proved

| Statement | Name |
| --- | --- |
| A command is refused and the owner is the same, or its handle was the current one and the turn goes up by one | `FATE`, `refused-keeps` |
| **An accepted command is refused whenever it is delivered again,** after any commands in between | `ONLY-ONCE` |
| The turn counts the accepted commands | `turns` |
| **An opening with another code** is refused with every handle, and the owner is the same | `failed-opening` |
| **The accepted commands are one history of CA33J:** the same replies in the same order, and the same end | `ONE-HISTORY` |
| The ticket at the end was granted what it had, and each accepted demand once | `TOTAL` |
| **An earlier owner accepts its handle again,** with any units, and both sides give the same next handle | `FORK`, `handles-cross` |
| A client who sees each answer sends one such list, and uses its answers in that order | `CLIENT` |

With CA33J's `HISTORY` the replies are then those of CA31J's batch of the accepted demands. `TOTAL` needs a step that notes its units. The other theorems hold for every step.

**What `ONE-HISTORY` assumes** is written into `threaded`: each command goes to the owner that the one before it left. That is the premise about sequencing. Nothing in this step proves it of a program outside.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Six commands once, and each of them twice | The same accepted answers and the same end | `each-once`, `each-twice` |
| A command too early, and an old one much later | Both refused | `late` |
| **Another code behind a pause, then a demand, then the right code** | Two refusals. The same handle opens, and all four units count | `wrong-code` |
| Closed without ever being opened | Accepted, and nothing after it | `never-opened` |
| The handle of another desk, and opening twice | Refused | `others` |
| **An earlier owner used again** | Both demands are accepted | `forked` |
| The same two demands to one owner | The second is refused | `not-forked` |

| Wrong account | Refused file |
| --- | --- |
| An owner that knows of a demand to its earlier copy | `ForkIsNoFault` |
| A refusal that uses the handle up | `RefusalUsesHandle` |
| An act without a handle | `NoHandle` |

I also planted eleven faults in copies of `Owner`, such as a handle that isn't compared, a refused command that is served all the same, or a wrong code that closes. Agda refused all eleven.

## 5. Compiled

[`agda/ca34j/run.py`](../../agda/ca34j/run.py) compares with a journal that only knows which acts were accepted, and takes the replies from CA31J's account.

**All answers agree** in 12,771 runs with 82,971 commands, and in the same runs without their refused commands. Of these commands 43,659 were accepted. 8,729 were delivered again after they had been accepted, and all of those were refused. In 2,551 cases a wrong code came first and the right one then opened with the same handle. For 4,257 earlier owners that are used twice, both sides go on like two journals. In 1,150 of them both accept a demand with the same handle.

**Thousands of demands,** each of one unit, with CA33J's question. Its code has 2,316 numbers.

| Way, 4,096 demands | Steps over codes | Commands | Demands met | Solver starts |
| --- | ---: | ---: | ---: | ---: |
| CA33J's session | 2,317 | | 4,096 | 128 |
| Owner, each command once | 2,317 | 4,097 | 4,096 | 128 |
| Owner, each demand twice | 2,317 | 8,193 | 4,096 | 128 |
| Owner, units worked out | 2,317 | 4,097 | 4,096 | 128 |

**Time and memory.** Milliseconds for one request in a new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. The live data is the most that a collection saw, in a run of its own where every collection is a complete one, after each 64 kB (`-A64k -G1`). A process without a request takes 3.4 (3.2 to 4.6) and holds 54 kB.

| Way | 1,024 | 4,096 | 16,384 | Live, kB: 1,024 | 4,096 | 16,384 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CA33J's session | 6.3 (5.9 to 6.6) | 6.6 (6.2 to 8.6) | 8.8 (8.5 to 10.4) | 296 | 390 | 761 |
| Owner, each command once | 6.5 (5.9 to 7.7) | 7.1 (6.8 to 8.1) | 10.2 (9.8 to 11.3) | 294 | 391 | 748 |
| **The same, units worked out** | 6.2 (6.0 to 8.2) | 6.8 (6.6 to 7.1) | 9.9 (9.3 to 13.5) | **265** | **265** | **265** |
| Owner, each demand twice | 6.3 (5.6 to 6.9) | 7.4 (7.0 to 8.0) | 12.0 (11.4 to 13.2) | 294 | 394 | 764 |
| Owner, all commands listed first | 6.3 (5.9 to 8.2) | 7.6 (6.9 to 9.7) | 13.3 (12.9 to 13.8) | 368 | 684 | 1,930 |

**The step that works the units out** is `evaluated` in `Program`. It is `short` with the units looked at first, so it needs `Agda.Builtin.Strict` and isn't in the core. The theorems hold for every step, so also for this one.

Four processors, and nothing else ran beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- **A handle is two numbers, and anybody can write them down.** This protects against accidents, not against a sender who guesses.
- **Two owners need two desk numbers.** Whoever makes them has to see to that. With the same number, each takes the other's handles.
- **A sender whose answer got lost has no way on.** A repeated command says only that it isn't current, not what its answer was. Keeping the last answer would solve that, and wasn't asked for.
- An owner lives in one process, like its ticket.
- The refusal of a wrong code still costs the comparison up to the first number that differs.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh` | I ran the parts that this step's files reach: `roots` and `clients` passed. Of the study parts I ran this step's own directories: each client accepted, each refused file refused for its reason. No file that the other groups read is changed since the base, and their landed state passed in CI. They are left to CI |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca34j/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34j/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Assumed:** that each command goes to the newest owner. **Trusted for section 5 only:** the parts of the program that add up, read and print, Agda's compiler, GHC and the Python account.
