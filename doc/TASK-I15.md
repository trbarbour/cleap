# Task brief: step I15 (Lean modules: the experiment checked in, the tools, one converted group)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/TASK-MODULES.md` (M1, M2), `doc/REVIEW-I12-V23-P22-G13-M7-A8.md`, and `doc/DESIGN.md` L25, L26

**Near the root:** I15.1 and I15.2 nothing. **I15.3 edits `KicsLean`, below everything: it lands last in its round, alone.**

## Goal and scope

`doc/TASK-MODULES.md` adopts Lean's modules and asks for the evidence first. Two of us have now run the experiment, and it comes out for modules on our pinned Lean. This step checks it in, prepares the tools, corrects two notes, and converts one closed group.

It is judged on what a client can see (L25). **It isn't the way to faster landings:** the generous estimate for the finished migration is a quarter of the compile seconds, and nothing is gained before a chain is converted to its end. Step I14 is the way.

Parts, in stop order:

- **I15.1** The experiment, runnable, with a generator in it.
- **I15.2** The tools read module headers, and the two notes are corrected.
- **I15.3** One closed group of `KicsLean`.

You may edit `scripts/`, `Experiments/` or a scratch package beside it, the two notes, and for I15.3 the group and the check files that read bodies.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run twice, independently, on Lean 4.25.0 (scratch projects; `experimental.module`; artifact cache off):

| Edit of A, where C imports B imports A | All legacy | All modules | C legacy |
| --- | --- | --- | --- |
| a private helper, or a hidden body | A B C | **A** | A C |
| an exposed body | A B C | A B C | A B C |
| a proof of a public theorem | A B C | A, in most trials | A B C |

- With a generator in A that B imports for elaboration (`meta import`), an edit of the generator rebuilds A and B, and stops there if B's public output is the same. With `public meta import` it goes on.
- **A body that is compiled for elaboration leaks into the public file of its module.** Even a client that only uses the proofs of that module is then rebuilt. So the data and the laws go in one module and the generator in another.
- Two proof edits of five did spread (from `by simp [f]` to `by unfold f; rfl`). The cause isn't known.
- REPORT-I6, F2, and `doc/integration/merge-log.md`, section 3.4, say that modules don't stop such a change. That doesn't hold for a fully converted chain.

**A hazard for the audit, found by trying it.** Inside a module, a definition whose body is hidden is shown by the environment as an **axiom** (`ConstantInfo.axiomInfo`). With `import all`, and from a legacy file, the body is there. So a reader that asks "is this an axiom?" gives a false alarm, and one that walks bodies and finds none could call the constant clean. The audit, the validator (`PairTarget`), the case compiler and the inventory all read bodies.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | The experiment's form | A script that makes its projects in a temporary directory, does each edit, and prints what was built again. It is run by hand and by a self-test that checks only the two rows that matter (hidden body, exposed body), since the rest may change with Lean. |
| N2 | The proof edits that spread | Compare the public file's parts for both cases and name what changed. If it can't be found in a day, the example is kept as unexplained. |
| N3 | `rebuild-sets.py` and every other reader of imports | The header as Lean's own parser gives it (`lake env lean --deps-json`, or the parser through Lean), or a small parser tested against it. An import line that isn't understood is an error and not the end of the header. |
| N4 | Reach under modules | Reported as an estimate, apart from what was observed to rebuild. |
| N5 | A missing body | "The body isn't available" is an answer of its own type in every reader that walks bodies. It is neither clean nor an axiom. The audit runs from a legacy file or with `import all`, and says which. |
| N6 | The group | Closed below: no unconverted import of ours. A provider, a client of its proofs, and one below that. Smallest first; propose it from the graph. |
| N7 | What is hidden | List what present clients use: names, equations, reductions, instances. Then decide what is promised. `@[expose]` and `import all` each with a reason. No blanket use of either. |
| N8 | Clients | Legacy files may import modules, so nothing above the group has to change. |

## Tests

| Id | Test |
| --- | --- |
| T1 | N1's two rows, and the row with a legacy client. |
| T2 | Headers with `module`, `public import`, `meta import`, `import all`, combined, with comments and `prelude`; an unknown modifier is an error. |
| T3 | A definition with a hidden body and an axiom, read from inside a module: N5's answer for the one, the axiom for the other. |
| T4 | A client that uses a promised law compiles; one that unfolds a hidden body or names a private helper fails, and for that reason. |
| T5 | The audit's verdict, the inventory and the generated evidence are unchanged by I15.3. |

## Acceptance criteria

1. T1 to T3, and the two notes corrected with a reference to the experiment.
2. For I15.3: T4 and T5, and the reasons of N7.
3. Nothing is claimed about build time that wasn't observed.

## Out of scope

Generators and the bridge. A new Lean version (its own pull request). A2.

## What to report back

`doc/reports/REPORT-I15.md`, `doc/trace/I15.md`: the next closed group, and what a generator needs before it can be split into laws and code.
