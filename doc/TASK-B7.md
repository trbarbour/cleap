# Task brief: step B7 (finishing the claims interface)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (its section on B6, P6's proposals 2 to 5, P7's proposals 1, 2 and 5), `doc/reports/REPORT-B6.md` (F2, F4, F6, proposals 2 to 6), `doc/reports/REPORT-P6.md` (F4, proposals 2 to 5), and `doc/DESIGN.md` D32, D41, D42, L19, L22

## Goal and scope

**Start this step when step E3 has merged.** It edits the generator and capability modules, whose imports E3 changes.

Step B6 built the interface: inspection apart from generation, claims that grow, a theorem of a named type, schedule evidence. Astra keeps all of it and lists refinements; steps P6 and P7 left a few more in the same modules. None changes what a claim means. Each removes a place where a client's result depends on a hand line, an import, or a position in an argument list.

Read on `main` at `e82cb18`: a claim generated at another schedule is named by the schedule's last component (`claimNamesAt`, `Cleap/Meta/PairGen.lean`), so two schedules of one short name in two namespaces collide; `GoodAtEveryFuel` is stated with `Completes.Good` (`KicsLean/Capability.lean`), which the claims match only once instances are known (`mkAppLate`); the typing source says "not conserving" for a pair result (`Cleap/Meta/Typing.lean`), though registration of `source` needs no conservation; and `B6Tests` pins a schedule with a solver that always answers unknown, which grows its resources and has no leaf progress.

Parts, in stop order:

- **B7.1** Names at a schedule.
- **B7.2** A generated proof that a program posts no atom.
- **B7.3** Transfer of schedule evidence.
- **B7.4** Goodness on the split interface.
- **B7.5** Statements read by binder name.
- **B7.6** Ownership where instances are selected; annotations; wording.

`doc/TASK-S9.md`, `doc/TASK-P8.md`, `doc/TASK-P9.md` and `doc/TASK-V8.md` may still be running; none edits the modules below except P8, which may touch the emitted proof of two instance laws in `Cleap/Meta/Connect.lean`.

You may edit `Cleap/Meta/Capability.lean`, `PairGen.lean` (the claims section), `Typing.lean` (the report's wording), `Connect.lean` (the generated goodness), `KicsLean/Capability.lean`, `Cleap/Bridge/Statement.lean` (add lemmas), `PathRun.lean`, and tests. Don't change the meaning of any claim statement.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | Names | A claim generated at a schedule other than the query's stated one **always** carries that schedule's full hierarchical name. The short name is kept for the stated schedule. The convention doesn't switch when a collision appears: that would make a name depend on unrelated imports. |
| Y2 | No atom | The generator attempts `q.noAtom` when the reader's classification says the program posts none. Only the checked proof discharges the premise of the route that needs growth of resources alone; the classification triggers the attempt and proves nothing. |
| Y3 | Transfer | Growth of resources transfers to a schedule that eventually dominates in fuel and nodes. Progress along a leaf transfers only with the same solver at corresponding stages, or with a theorem that carries success from one solver to the other. Domination in credit alone is not accepted, and the always-unknown schedule with more credit is the pinned counterexample. |
| Y4 | Goodness | `GoodAtEveryFuel` and the generated `q.good` are stated at `Simulates.Good []`. For each flat type an explicit bridge to the untyped goodness is kept, by a stated lemma; nothing relies on two independently synthesised instances unfolding to the same predicate. Then check whether delayed application (`mkAppLate`) is still needed, and remove it if not. |
| Y5 | The binding search | Not migrated here. Its remaining theorems move later, by the facts they use; the stronger untyped existence stays for the types that prove it, and no typing premise is added silently to an old theorem. This step only lists, for each, which facts it uses. |
| Y6 | Reading a statement | One checked decoder per family of statements, by binder name. Expected names are a small versioned interface. The decoder checks the head, each role and its type, and rebuilds the proposition for a definitional comparison. An inserted implicit argument is harmless; a missing or renamed role gives a diagnostic that names it. A name alone authorises no registration. |
| Y7 | Ownership | Enforced where a query selects its runtime instances: the selected declarations are recorded; the probe in the bound proof is checked to be the probe the search uses; the owner of the head lift is checked through transported instances. A local experiment that never enters a public claim is allowed. Use of the product's internal module outside the owner's construction modules is flagged by an import check. |
| Y8 | Reusable evidence | An explicit annotation marks a hand item reusable. A function-valued parameter doesn't. Estimates stay labelled, and uses per query are counted apart from unique library declarations. |
| Y9 | Wording | For a pair result the typing source says that typed source correspondence is available directly, and that the conversion from raw answers lacks conservation. The recursion limit in the constructor check is reported as an implementation limit on depth, not a restriction on products. |
| Y10 | One encoder | Step P5's test encoders for pairs are replaced by the registered ones, with the equalities kept as migration tests. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | Growth of resources for a schedule that eventually dominates one that has it | Required for B7.3 |
| H2 | Leaf progress for a schedule with the same solver at corresponding stages and at least the leaf allowance; the doubled schedule of step B6 as an instance | Required for B7.3 |
| H3 | A schedule with twice the credit of the default at every stage and the always-unknown solver: growth of resources holds and leaf progress fails | Required, pinned |
| H4 | `q.noAtom` generated for step B6's query without atoms, and its coverage at a schedule with growth of resources only, with no hand line | Required for B7.2 |
| H5 | The bridges of Y4 for the lifted numbers, bits and one generated flat type | Required for B7.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| O1 | Two schedules named `fast` in two namespaces; coverage of one query at each | Two declarations, both registered, neither refused |
| O2 | The same query's names with only one of the two imported | The same names as in O1 |
| O3 | A program the classification calls atom-free but whose proof fails (hand-built) | No `q.noAtom`; the resources-only route unavailable, naming the missing proof |
| O4 | A claim statement with one implicit argument inserted before the roles | Decoded; registration unchanged |
| O5 | A claim statement with a role renamed | Refused, naming the role |
| O6 | A theorem whose binders have the expected names and another head | Refused |
| O7 | A query whose bound proof uses another probe than its search | Refused at Y7's check |
| O8 | A module outside the owner's that imports the product's internal module | Flagged |
| O9 | Every pinned record | Unchanged, or each change listed; no record names the untyped goodness for a generated query |
| O10 | `#logic_typing` for step P7's pair query | Y9's wording |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B7.1: O1, O2. B7.2: H4, O3. B7.3: H1 to H3.
- [ ] B7.4: H5, O9, and Y5's list. B7.5: O4 to O6. B7.6: O7, O8, O10, Y10.
- [ ] No claim registered before this step is dropped or changes meaning.
- [ ] `doc/TRACE.md` gains section 85. `doc/reports/REPORT-B7.md` is added.

## Out of scope

- Migrating the binding search (Y5).
- Any new rule or emitter; pair results in the generator.
- A second owner or a transport with parameters (D42).

## What to report back

In `doc/reports/REPORT-B7.md`: the status of each criterion and theorem; **design findings** against D32, D41, D42, L19 and Y1–Y10, with evidence (this matters most). In particular: whether delayed application could go; what Y6's interface of names is, and what it would cost to version; where Y7's check found a mismatch, if anywhere; what Y5's list says about migrating the binding search; and whether any client still needs a hand line on the supported route. Don't edit `doc/DESIGN.md`; propose changes in the report.
