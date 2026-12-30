# Report: step CA35J (getting a lost answer again)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35J · Trace [`doc/trace/CA35J.md`](../trace/CA35J.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35J/`](../../agda/clients/CA35J), [`agda/test/refused/CA35J/`](../../agda/test/refused/CA35J), [`agda/ca35j/`](../../agda/ca35j)

## 1. Answer

**A sender whose answer got lost can now go on.** They send the same command once more and get the same answer, with the current handle. Nothing is granted for that, and it works any number of times. CA34J's owner refused such a command, so the sender had no way on.

**Only the last accepted command can be recovered, and only unchanged.** The old handle with another act is refused, and so is every older command. Refused commands in between don't matter. A pause in between does, because a pause is an accepted command itself.

**The accepted history is CA34J's, exactly.** The keeper has CA34J's owner inside. For every list of commands, that owner goes the same way as without the kept answer. So the replies and the end are still those of one CA33J history, and each accepted demand counts once.

**A client on a line that loses answers ends like the same client on a good line,** if each command is sent again until its answer comes. This is proved for every client and every number of losses.

**At most one answer is kept,** and the type sees to that. In compiled code it takes 40 to 128 bytes. Live data stays level at 269 kB for up to 16,384 demands, against 265 kB without it. Keeping every answer takes 2,721 kB.

**This needs one sender for each handle, and one newest keeper.** If two senders both demand one unit with the same handle, one unit is granted and both are told so. A keeper can't tell the second one from a retry.

**Recommendation:** use it wherever an answer can get lost. It costs no time that I could measure. This stays a study; the shared client is unchanged.

## 2. How it works

| Module | Content |
| --- | --- |
| `Recovery` | The keeper, `recover`, a list of commands, and clients on a line that loses answers |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**A keeper** is CA34J's owner, and beside it nothing or one accepted act with its answer. The handle isn't stored: it is the one just before the current one.

**Each command goes to CA34J's `serve` first.** If that accepts it, the act and the answer replace the kept ones. If it refuses, the keeper looks whether this is the kept command:

| Handle | Act | Answer |
| --- | --- | --- |
| The current one | Any | CA34J's |
| The one just before | The kept one | `again`, with the kept answer |
| The one just before | Another one | `declined`, with CA34J's reason |
| Any other | Any | `declined`, with CA34J's reason |

**The sender can see whether an answer is new or comes again.** The two have different constructors.

**The handle is looked at first.** An old opening costs no comparison of codes. The last opening once more costs a second full comparison.

## 3. What is proved

| Statement | Name |
| --- | --- |
| A command is new exactly if CA34J's owner accepts it, with the same answer, and the owner afterwards is the same. Also for lists | `AGREES`, `ALL-AGREE` |
| **The new answers are one history of CA33J:** the same replies in the same order, and the same end | `HISTORY` |
| Each accepted demand adds its units once, and a repeated one adds nothing | `TOTAL` |
| **The same command right after it** gets the same answer, and the keeper is equal to what it was | `AGAIN` |
| **The same after any commands of which none was accepted** | `RECOVERS`, `quiet` |
| An answer comes again only for the kept act and the handle just before, and nothing changes | `BACK` |
| **Another act with the old handle** is refused, and the keeper is equal | `CHANGED` |
| **An older command** is refused as soon as anything was accepted after it, and the keeper is equal | `OLDER` |
| The handle in an answer, new or not, is the current one. After a closing there is none | `HANDLES`, `always-right` |
| **A client with losses** ends with the same keeper and has heard the same as without | `insisting`, `LOSSY` |

All of this holds for every question, step, keeper and command. `HANDLES` needs a keeper that was reached from a new one, and `TOTAL` needs a step that notes its units.

**The premise is CA34J's:** `delivered` gives each command to the keeper that the one before it left. A keeper is a value, so an earlier one can be used again, and CA34J's `FORK` holds for the owner inside.

**The bound on answers is the type `Maybe Kept`.** It is no bound on bytes: an answer that nobody looks at is an unfinished computation, and it holds what it needs. Bytes are measured in section 5.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| **The answer to every command is lost once,** to one demand twice, and to the closing | Each comes again. Six commands count, with five units | `every-one-lost` |
| **Four refused commands in between** | The answer comes again | `refusals-between` |
| A wrong code behind a pause, and then the pause again | `paused` again, and the right code still opens | `wrong-code-between` |
| **A pause in between** | The demand is refused, and the pause can be recovered | `pause-between` |
| **Four other acts with the old handle** | Refused. The right one then gets its answer | `changed` |
| The same demand with three handles | Only the last one comes again | `older` |
| After closing | Only the closing comes again | `after-closing` |
| **An earlier keeper used again** | Each side answers its own demand again and refuses the other's | `forked` |
| CA34J's client, with 0, 1, 2, 3 and 4 lost answers | The same as without losses | `good-line`, `bad-line` |

| Wrong account | Refused file |
| --- | --- |
| The kept answer comes for another number of units | `ChangedGetsAnswer` |
| A demand that comes again moves the owner on | `RetryGrants` |
| The answer from before a pause is still kept | `OlderIsKept` |

Each refused file has a neighbour in it that is accepted. I also planted thirteen faults in copies of `Recovery`, such as a handle or an act that isn't compared, or a refusal that forgets the answer. Agda refused all thirteen.

## 5. Compiled

[`agda/ca35j/run.py`](../../agda/ca35j/run.py) compares with a journal in Python that keeps no answer. It knows which acts were accepted, and works the last answer out again from the acts before it.

**All answers agree** in 12,771 runs with 83,157 commands, and in runs with only their 25,275 accepted commands. 15,467 commands got their answer again: 6,767 openings, 5,253 demands, 1,919 pauses and 1,528 closings, of these 6,091 after a refusal in between. 4,026 commands with the old handle and another act were refused, and 2,779 older ones. 4,257 earlier keepers that are used twice go on like two journals.

**Thousands of demands,** each of one unit, with CA33J's question. Its code has 2,316 numbers. The step works out the units granted, as CA34J recommends.

| Way, 4,096 demands | Steps over codes | Commands | Acts compared | Demands met | Solver starts |
| --- | ---: | ---: | ---: | ---: | ---: |
| CA34J's owner | 2,317 | 4,097 | | 4,096 | 128 |
| One kept answer | 2,317 | 4,097 | 0 | 4,096 | 128 |
| **The same, each first answer lost** | 4,634 | 8,194 | 4,097 | 4,096 | 128 |

A lost answer costs the comparison and no other work.

**Time and live data.** Milliseconds for one request in a new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. The live data is the most that a collection saw, in a run of its own where every collection is a complete one, after each 64 kB (`-A64k -G1`). A process without a request takes 3.6 (3.0 to 4.2) and holds 54 kB.

| Way | 1,024 | 4,096 | 16,384 | Live, kB: 1,024 | 4,096 | 16,384 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CA34J's owner | 6.3 (5.4 to 8.7) | 6.7 (6.1 to 7.2) | 9.5 (8.4 to 12.1) | 265 | 265 | 265 |
| **One kept answer** | 6.3 (5.2 to 7.3) | 6.5 (6.0 to 11.9) | 9.5 (9.0 to 10.0) | **269** | **269** | **269** |
| The same, each first answer lost | 6.0 (5.7 to 6.4) | 7.4 (6.7 to 7.8) | 10.7 (10.0 to 11.4) | 266 | 266 | 266 |
| Every answer kept | 6.9 (6.3 to 7.5) | 7.7 (6.5 to 8.7) | 17.4 (15.5 to 19.8) | 592 | 969 | 2,721 |

**Bytes for one kept answer.** Here 16 or 64 desks are held at once, all of them through 32 walks at the end. The table has the difference in live data between keeping and forgetting the last answers, for one desk. Both numbers of desks give the same.

| Last accepted command | Bytes |
| --- | ---: |
| An opening | 120 |
| A demand | 128 |
| A pause | 120 |
| A closing | 40 |

**A kept opening doesn't hold a second code.** The open session holds the code that it was opened with anyway, and the kept act points to the same one. That is why its 2,316 numbers don't show.

**A trap on the way:** at first the live data grew by 23 bytes for each demand. This came from my model of the line, which counted its commands without looking at the count, and not from the keeper. `always` in `Program` looks at it.

Four processors, and nothing else ran beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- **Two senders with the same handle and the same act are one to the keeper.** A name for each request would tell them apart. That needs somebody who gives out names.
- **A sender who is two answers behind has no way on.** They can't be with one command at a time, as `LOSSY` assumes.
- The keeper has to outlive the loss. It lives in one process, like CA34J's owner, and a crash loses both.
- A handle is still two numbers that anybody can write down. Whoever guesses the last command gets its answer.
- This is no promise that a command counts exactly once whatever happens. It counts at most once at one keeper, and once if the sender goes on until an answer comes.
- The bytes are those of this question, whose answers are a few numbers.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh` | I ran the part `clients`, which passed, and the inventory gate. Of `roots` I ran the audit for this step's three modules, and of the study parts this step's own files, by `check.sh`'s own functions: each client accepted, each refused file refused for its reason. The whole parts `roots` and the study groups are left to CI. Nothing that they read is changed |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca35j/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35j/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times, live data and bytes. **Assumed:** that each command goes to the newest keeper, and that a handle has one sender. **Trusted for section 5 only:** the parts of the program that add up, read and print, Agda's compiler, GHC and the Python account.
