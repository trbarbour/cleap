# Step CA12D: the bounded payment relation, solved directly (24 December)

Source: `doc/TASK-AGDA-AFTER-488.md`, CA12D; `doc/REVIEW-AGDA-THROUGH-488.md`, "Independent check of the change query". Report `doc/reports/REPORT-CA12D.md`. Started at `358a91a185df26274b9823186eb7c33230a65e7b`. New files only, under `agda/clients/CA12D/`, `agda/test/refused/CA12D/` and `agda/ca12d/`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A separate specification | `Interval.Solution` | Its module imports no walk and no tree |
| CA10F's walk twice, with a local pure equality test | `Replay.reference`, `test` | Independent draws in `run.py` |
| No payment implementation or fixture | None read or imported | Imports in `agda/clients/CA12D` |
| An ascending interval of y, x reconstructed, only that interval listed | `interval`, `payments` | `candidates-counted` |
| Feasibility before natural subtraction | `span`; `minus-restores` has a premise | `overpaid`; `refused/CA12D/Overpayment` |
| Each solution exactly once | `interval≅` | Accepted |
| The order, by comparison with the two draws | `reference-answers`, `same-outcome` | `refused/CA12D/OtherOrder` |
| Filter by the price formula | `affordable`, `price`, `price-law`, `returned≅` | `flat-is-too-low`; `ZeroBoundPrice` |
| The path status separately, with zero bounds | `reference-status`, `finishes`, `stays-cut` | `zero-bounds`, `nothing-to-pay`; `LastPriceIsNotNeed` |
| Two interfaces | `replay`; `solve` with `Solved` | `solve-lists`, `solved-examples` |
| An early refutation can't replace a cut | `refuted-is-cut`, `no-shortcut` | `RefutedIsNotFinished`, `RefutationNeedsFuel` |
| (120, 120, 60) at 90, 121, 180; target 241 | `at-90`, `at-121`, `at-180`, `at-241`, `at-241-late` | Compiled too, in `recorded.txt` |
| Parity gaps, zero, overpayment | `parity-gap`, `nothing-to-pay`, `overpaid` | By `refl` |
| A locally generated grid control | `run.py`: 4,905 queries, four faulty accounts | `recorded.txt` |
| Counts of candidate pairs | `tried`, `tried-all`, `candidates` | `grid-and-interval`; compared with `run.py` |
| A compiled small comparison | `Program`, `ca12d/Main` | Outputs equal; bytes allocated |
| A theorem on the local walk only | `same-outcome` | Report §1 and §9 |

## Modules

All under `agda/`, with `--safe --cubical-compatible` in the file and `--safe -W error` from the library file.

| Path | Class | Reachable builtins (`Agda.Builtin.`) |
| --- | --- | --- |
| `clients/CA12D/Numbers.agda`, `Interval.agda` | Verified core | Bool, Equality, List, Maybe, Nat, Sigma, Unit; `Agda.Primitive` |
| `clients/CA12D/Replay.agda`, `Controls.agda` | Verified core | Those, and Char, Float, Int, Reflection, String, Word through `CA10F.Closed` |
| `clients/CA12D/Program.agda` | Executable support | The same 14. No `Strict` |
| `ca12d/Main.agda` | Excluded: input and output, one postulate, no `--safe` | Those and IO |
| `test/refused/CA12D/*.agda` | Excluded: six files that must be refused | |

## Decisions, and what was rejected

**The proof goes by induction on the first bound.** The alternative was to show that both lists are sorted and have the same members. The induction needs no theory of sorted lists, and gives the order directly.

**The filter compares sums.** With t moved to the other side no premise is needed when a payment isn't a solution. The formula with a difference is a separate definition, with a law that holds for solutions.

**Allocation and counts, and no time.** The question was how much enumeration is saved, and counts answer it exactly. Timing would have needed an exclusive slot.

**If this were designed afresh today** (Architecture §9): the same split. What decides it is target 241 at fuel 90, where the search and the solver know different things. One result type for both would lose one of them.

## Left open

The link from a generated query to `reference`. Other sets of coins. A replay that stops at the first payment that costs too much.
