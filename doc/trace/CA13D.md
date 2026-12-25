# Step CA13D: the affordable solution interval (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13D; `doc/REVIEW-AGDA-DURING-502.md`, section 2. Report `doc/reports/REPORT-CA13D.md`. Started at `fc3044219e04c35b14e88c5f5226a5a1c39301d9`. New files only, under `agda/clients/CA13D/`, `agda/test/refused/CA13D/` and `agda/ca13d/`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| From CA11H's tied query and its closed description | `Tied.change-interval`, through `CA11H.Closed.closed` | Accepted; the generated search in `run.py` |
| Solutions in the order of increasing y | `Draws.request-ordered`, `General.pays-ordered`, `one-order` | Lists compared in order |
| Feasible endpoints | `lowest`, `highest`; `solutions-to`, `solutions-from` | `too-much`, `between`, `no-ones` |
| The price from the two draws | `drawn-to`, `drawn-from`; `request-to`, `request-from` | Prices spent unit by unit in `run.py` |
| Monotone for q ≥ 2: prove or refute | Proved: `due-mono`. At q = 1 refuted: `falls-at-one` | `refused/CA13D/FallsAtOne` |
| No truncated subtraction without a bound | `restores` has the premise; `charge` is a sum | `refused/CA13D/PastTheTarget` |
| Empty, or first, last and count, at any fuel | `Span`, `affordable`, `proper` | `at-the-edges`; `counted`, `change-count` |
| Sound, complete, with every tie | `sound`, `complete`, `ties` | `refused/CA13D/TieLeftOut`, `DivisionAlone` |
| The arithmetic cost model | `Cost.affordableᵗ`, `same`, `cost` | At most 45, and 45 is reached |
| q = 2 against the actual ordered result, all bounds and fuels | `change-interval`, `every-search` | 4,904 requests |
| The status by its own rule | `request-status`, `change-ends`, `ends-to`, `ends-from` | `refused/CA13D/EndedByCount` |
| The general model separate from generated code | `Arithmetic` to `Cost` import no generated program | The imports; `Tied` is the bridge |
| Independent bounded enumeration | `run.py` | 13,904 requests, four faulty accounts |
| Impossible, zero, endpoints, interior, ties, and q = 1 | `Controls` | By `refl` |
| Why an exact count can't establish exhaustion | `no-rule` (a rule without the fuel), `all-there-and-cut`, `none-and-cut` | Report §4 |
| No new solver needed | None imported | The imports |

## Modules

All under `agda/`, with `--safe --cubical-compatible` in the file and `--safe -W error` from the library file.

| Path | Class | Modules of ours reached, itself included | Reachable builtins (`Agda.Builtin.`) |
| --- | --- | --- | --- |
| `clients/CA13D/Arithmetic.agda`, `Draws.agda`, `Threshold.agda`, `General.agda`, `Cost.agda` | Verified core | 5, 6, 7, 8, 8 | Bool, Equality, List, Maybe, Nat, Sigma, Unit; `Agda.Primitive` |
| `clients/CA13D/Tied.agda`, `Controls.agda` | Verified core | 69, 70 | Those, and Char, Float, Int, Reflection, String, Word through CA11H |
| `clients/CA13D/Program.agda` | Executable support | 27 | The same 14. No `Strict` |
| `ca13d/Main.agda` | Excluded: input and output, one postulate, no `--safe` | | Those and IO |
| `test/refused/CA13D/*.agda` | Excluded: six files that must be refused | | |

## Decisions, and what was rejected

**A closed form, and no bisection.** Monotone prices allow a bisection with about log c tests. The price is linear up to two units, so a division is wrong by at most two coins, and three tests settle it. The bisection would have needed a loop with a measure, and more operations.

**Two lists in one strict order with the same members are equal.** The alternative is an induction on the bounds that follows the interval through each step. For any q the interval then moves in jumps, while membership and order are both short proofs. It also gives `covered` from the same lemma.

**The model draws for itself.** `Draws.draw` repeats three lines of `CA10F.Closed.walk`, and `Tied` proves the two equal. Importing it would have brought the generator and CA10F's programs into the general part.

**The price with t added.** With t and the fuel on one side, the price is a sum of naturals. A price as a number needs b + c + … − t, which is a true difference only for solutions.

**A checked arrangement of sums.** `arrange` compares two sums by sorting their terms, and proves it once. The Cubical library's solver is in cubical mode, which the compatible core can't import.

**If this were designed afresh today** (Architecture §9): the same procedure, with the operations counted from the start, so that `Cost` wouldn't need a second text and `same`.

## Left open

The affordable solutions at q = 1, which are found by a different rule. A generated query for another coin, or for three.
