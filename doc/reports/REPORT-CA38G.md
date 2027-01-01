# Report: step CA38G (direct counting pays for no choice of blocks twice)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38G · Builds on [CA37G](REPORT-CA37G.md) · Trace [`doc/trace/CA38G.md`](../trace/CA38G.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38G/`](../../agda/clients/CA38G), [`agda/test/refused/CA38G/`](../../agda/test/refused/CA38G), [`agda/ca38g/`](../../agda/ca38g)

## 1. Answer

**CA37G's direct count never pays twice for the same choice of blocks.** That is now proved for every family, every budget and every way to divide it into turns. Before, only a model in Python said so.

**A credit that is divided into turns never costs more than one turn with all of it, and its limits are never wider.** It costs less only if its limits meet before the work is done. Both are proved.

**What was paid before the direct count isn't free.** The list of paid choices doesn't depend on what an earlier client solved. Known limits can only end the count sooner.

CA37G's program is unchanged, and no change is proposed.

## 2. What a choice is

A choice is a list of bits, one for each block of the family, the oldest first. Two blocks that are equal have two places. So a choice doesn't depend on the small block that a solve leaves, which may look like another one.

`Labelled` gives CA37G's own walk members that carry such a tag. Without the tags every step, limit and payment is the one of the landed program (`bare-step`, `bare-go`), so nothing is proved about a copy. The list `log g` has an entry for each of the first g solves: the choice, and the number of tuples that was found, 0 if none.

| Module | Content |
| --- | --- |
| `Labels` | Choices and tags |
| `Steps`, `Labelled` | The list of what is paid for. The walk with tags, and without them |
| `Unique` | Nothing is paid for twice |
| `Meaning` | What a choice says about the blocks at the beginning |
| `Turns` | Turns beside one turn, and beside `go` |
| `OfBlocks` | The theorems for every family of blocks |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. Why nothing comes twice

`Future W p` describes the choices that unfinished work W may still pay for. An open union with first member a has three kinds:

1. a with one member that it hasn't met yet,
2. a with at least two of the others, from the inner union,
3. at least two of the others, without a.

Each member has one block of its own, which no other member of its union has. A solve of a with m pays for a choice of the first kind. Another choice of that kind lacks m's own block. One of the second kind has the own block of some third member. One of the third kind lacks a's own block. So the paid choice differs from all that may follow, and the future only shrinks. An unfinished inner union is inside the second kind of the union around it, at every depth.

Failed solves, covered members and stops need nothing more. Each of them only leaves out some of the future.

## 4. What is proved

| Statement | Name |
| --- | --- |
| **Any two entries of the list differ in a block** | `paid-once` |
| **The landed program pays exactly the first entries of this list,** from any limits and after any turns, and not more than its credit | `turns-pay` |
| Each entry has at least two blocks, and only blocks that show something | `paid-chosen` |
| The number of an entry is the number of tuples that all its blocks show | `paid-numbers` |
| A stop anywhere: the list goes on where it was | `log-in-parts` |
| **Turns never pay more than one turn with the same credit** | `never-dearer`, `turns-not-dearer` |
| **They end with the same work and the same payments, or their limits have met** | `same-or-met` |
| From safe limits their limits are at least as narrow as those of the one turn | `turns-not-wider` |
| For `go`, the work without the test, two budgets and their sum are equal, limits included | `go-in-parts` |

`go-in-parts` starts the second budget from the limits that the first one started from. `turn` starts it from the better ones that the first one found. That is why turns can have narrower limits and less to pay, and never the reverse.

These hold for every number of blocks, of positions and of hidden names. `Turns` and `Unique` hold for any members and any solve, without a law.

## 5. Controls

The oldest block is the first bit.

| Case | Choices that are paid for, with the number of tuples | Name |
| --- | --- | --- |
| **Three blocks of one bit: x is 1, x is 0, no condition** | 011: 1, 101: 1, 111: 0, 110: 0 | `early-log` |
| The same with 4 at once, and with 3 and then 1 | 4 solves, and 3, since the limits meet after the third one | `early-turns` |
| The same with 2 and then 2 | 4 solves | `late-turns` |
| The same from the limits 2 and 3, and from 2 and 2 | 4 solves, and none | `known-before` |
| x is 1, x is 0, x is 1: a solve that finds nothing, and a covered block | 011: 0, 101: 1, 110: 0. Never 111 | `apart-log` |
| Five blocks that are equal | 00011, 00110, 01100, 11000, each 1 | `equal-log` |
| A block that shows nothing in the middle | 101: 1 | `gap-log` |
| No block, one block, no budget | Nothing | `few-logs` |

| Wrong account | Refused file |
| --- | --- |
| Turns with 3 and 1 pay 4 for the three blocks | `TurnsPayAll` |
| The second pair of equal blocks is the first one again | `EqualIsOne` |
| Solves are free if limits were known before | `KnownIsFree` |

Each refused file has a neighbour in it that is accepted. I also planted fourteen faults in copies of the definitions, such as a wrong own block or a list that repeats an entry. Agda refused all of them.

**Two blocks can't show the difference between turns and one turn.** They need one solve, and a turn without credit finds no better limits. So three blocks are the fewest.

## 6. Compiled

[`agda/ca38g/run.py`](../../agda/ca38g/run.py) compares the lists with CA37G's model in Python, which shares no code with the program. The tuples of each choice are counted there from the blocks' tuples.

**11,500 families agree** in every choice, in their order and in their numbers. Each family got its own list of budgets.

| Families | Number | Solves of one turn | Empty ones | Solves of the turns | Families whose turns pay less |
| --- | ---: | ---: | ---: | ---: | ---: |
| CA35F's comparison | 8,000 | 37,831 | 10,964 | 37,815 | 16 |
| 3 to 6 blocks on one or two bits | 2,000 | 11,030 | 2,860 | 11,005 | 25 |
| 5 to 9 blocks, of which some four share a tuple | 1,000 | 25,228 | 6,739 | 25,228 | 0 |
| The same, with repeated blocks and an empty one | 500 | 15,919 | 3,792 | 15,919 | 0 |

**Divided credit hardly ever saves anything.** It did so in 41 of these families, by one solve each. It is a fact about the test in `turn`, and no reason to divide a credit.

No times were measured, since the program that runs is CA37G's. The tags are for the proof.

## 7. Limits

- The theorems are about one direct count. A client that solves pairs first and then counts directly pays for some pairs twice, once in each part. A view of the earlier answers would be needed to avoid that.
- Nothing is said here about which order of blocks needs fewest solves.
- The single solve of each block by itself is outside the credit, as in CA37G.
- Agda 2.8.0.2 stopped with an internal error while `after-step` was defined in a module with one more parameter that its type doesn't show. `Steps` therefore has two modules. Nothing was switched off.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh` | Part `clients` passed, and this step's refused files by the script's own function. The inventory gate passed. The whole part `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the eight modules named in `agda/ca38g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38g/run.py record'` | As in section 6. By hand, not in CI |
| `python3 -m mypy --strict agda/ca38g/run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 4 for all cases. **Tested:** the closed cases of section 5 inside Agda, and the finite comparison of section 6. **Argued, not proved:** that three blocks are the fewest. **Trusted for section 6 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
