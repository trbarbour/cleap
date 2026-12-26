# Report: step M71 (a client of the hidden numbers that are put back)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M71 · base: main cf83846a, Lean 4.36.0 · experiment: `Cleap/Bridge/M71Client.lean` · tests: `M71Tests.lean` · counts: `scripts/m71` · trace: `doc/trace/M71.md`

**A client that reads a full solution may go from one order of elimination to another exactly if its reader says the same of any two solutions with the same visible numbers.** For a reader of visible numbers that is always so.

- **It can be so for a reader of hidden numbers too**, where the rows tie them down.
- **Two orders can give different solutions back.** That happens in 145 of 888 systems with two orders to compare.
- **Each order gives back its own first solution**: the number that is put back first is the least of all, and each later one is the least for those before it. This is no least solution at every place, and there may be none.
- **Where a solution is the least at every place, all orders give that one back.** Then every reader is safe.

**Recommendation:** a client that stores or shows a solution should name the order that made it, or read only what the visible numbers settle. No rule, table, finder or default is changed by this step.

## 1. The client

Step M53 takes hidden unknowns out in some order. It leaves a relation about the unknowns that are kept, and puts the hidden numbers back for each point of it. Its theorem `same_visible` says that orders which keep the same unknowns have the same relation. It says nothing of the solutions.

`use P o y` takes the numbers `y` for the kept unknowns of the outcome `o`, and applies the reader `P` to the full solution. Where there is none, nothing comes out.

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `use_none` | nothing comes out exactly where no solution has these visible numbers |
| `use_same` | for a **settled** reader, two outcomes that keep the same unknowns are equal clients, for each point and with any ends |
| `use_every` | the client then says what the reader says of **every** solution over the point |
| `replace_iff` | **settled is the weakest condition**, if any right way to give a solution back may take the place of another |
| `settled_iff` | settled means: on solutions, the reader is a function of the visible numbers |
| `reads_same` | outcomes that keep **different** unknowns: a reader of places that both keep says the same, if the numbers at these places are the same |
| `carry` | a solution from one outcome has the numbers that any other outcome needs, and that one accepts them |
| `lift_first` | no solution over the point comes before the one that is given back, where the hidden numbers are compared in the order in which they are put back |
| `lift_least` | a solution that is least at every place is given back by every outcome |
| `use_derives` | the first number of the solution is a value of the original term |

**Settled** is the word here for: the reader says the same of any two solutions of the original rows that have the same visible numbers.

**The limit of `replace_iff`:** it is about all right ways to give a solution back, and not only about step M53's orders. For two given orders it is enough that the reader says the same of their two solutions, and that can be luck (`agree_by_luck`).

## 3. Examples and controls

The unknowns are `a, s, t`, and `a` is visible.

| Example | Result | Theorem |
| --- | --- | --- |
| `a ≤ 3s + 2t`, both orders | for 6 one gives `s = 2, t = 0`, the other `s = 0, t = 3` | `both_give` |
| A reader of `s` | 2 and 0, so it isn't settled | `hidden_differs` |
| A reader of `a`; a reader of `3s + 2t ≥ a` | the same for each `a`; the second one reads hidden numbers | `visible_same`, `enough_same` |
| A reader of "`s` or `t` is 0" | the same for both orders, by luck: `s = 1, t = 2` is a solution too | `agree_by_luck` |
| No least solution | the least `s` and the least `t` together are no solution | `no_least` |
| `1 ≤ s ≤ 2t`, `2t + 3s ≤ a` | `s = 1, t = 1` is least at both places, and it comes back, for each `a` from 5 on | `five_least` |
| **A chain that stopped** in the same system | it still has `s`, so it asks for two numbers | `stopped_keeps` |
| From the whole chain to the stopped one | the solution has the number for `s`, and it is accepted | `carried` |
| Readers of both | a reader of `a` says the same; a reader of `s` gets 1 or 2 for `a = 11` | `stopped_same`, `stopped_differs` |
| **Numbers in the wrong order** | `11, 2` is accepted and `2, 11` isn't | `swapped` |
| The same without a warning | `2, 3` and `3, 2` both have a solution, and the reader of `a` gets 2 or 3 | `swapped_silent` |
| Other places, as many numbers | refused here, but only by the rows | `other_places` |
| `t = a` | a reader of the hidden `t` is settled | `tied_same` |

**The kept places are part of what a client has to compare.** `use_same` asks for equal lists of places. The number of unknowns isn't enough.

## 4. How often it matters

`scripts/m71/run.sh` runs step M53's program on its three sets, and compares the orders that took the same unknowns out in another sequence. The visible numbers go from 0 to 3. What is counted was fixed before the first run.

| | 45 requests | Coefficients up to 3 | Coefficients up to 9 |
| --- | --- | --- | --- |
| Systems with two such orders | 34 | 603 | 251 |
| Points with a solution | 132 | 1,252 | 784 |
| The same solution from all orders | 87 | 996 | 653 |
| of these, least at every place as far as I searched | 85 | 902 | 491 |
| Another solution | 45 | 256 | 131 |
| Systems with such a point | 11 | 97 | 37 |

The search for a smaller solution goes through hidden numbers up to 6. It also found no solution that comes before one that was given back, in 6,351 cases. Step M53's script checks the solutions themselves on the original guards.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Ask for a settled reader by its type.** A client that gets only the visible numbers, by `settled_iff`, can't depend on the order.
- **P2. A display that shows hidden numbers should call them an example.** "The least numbers" would be wrong in general.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M71Tests`; `scripts/m71/run.sh DIR` (about a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main cf83846a with this step: `lake build --wfail` (2,361 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M71Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M71Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** which readers are settled only for step M53's own orders. A test that decides whether a given reader is settled isn't given.
