# Task brief: step I17E (what the recursion judge must know before it may decide an upgrade)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 1), `doc/REVIEW-I17D.md` (section 4) and `doc/DESIGN.md` L13, L20, D29

**Near the root:** none. `scripts/nat-recursion/` and its evidence. The production build, the pin, L13 and D29 stay as they are.

## Goal and scope

The judge of step I17D found that one changed line in Lean's core frees all of CLeaP from the new use of the choice axiom. Its result was reviewed and holds. Before such a judge may say that an upgrade keeps our guarantees, three holes have to be closed: what it looks at, what a changed definition does to the statements about it, and what a changed data type does.

Parts, in stop order:

- **I17E.1** The expected modules, from the build's targets.
- **I17E.2** Data types compared as units.
- **I17E.3** A record for each changed declaration, with what it affects and why it is allowed.
- **I17E.4** What is left on 4.38.0-rc2.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

The review's three points are repaired in a first form, run on both versions and not yet merged: reserved names for our modules are refused, a module that the baseline doesn't have is an error, and the 609 changed definitions are listed by their fingerprints. All controls pass and the result is unchanged. The review rightly asks for more, as below. **Not run:** the test with a second constructor. By reading, it should go through unnoticed at the theorem.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | The expected modules | From `lakefile.toml` and the files on disk, on each side, by a program that doesn't read the candidate's compiled environment. `AuditFixtures` is among the targets |
| J2 | Comparison | Both ways, against the expected list and against one another. Each difference has a reason in a file. A module that is missing on both sides is missing against the list |
| J3 | A data type | One unit: parameters, indices, constructors in order with their types, recursors with their rules, and the types defined together with it. A changed unit marks every statement that reaches one of its names for review, whether or not the statement's own text changed |
| J4 | A changed declaration | A fingerprint finds it. The record holds both versions in normal form, the public claims that reach it, the cause it shares with others, and the reason why the claims still say what they said. A second change under the same name needs a new record |
| J5 | Reasons | For a helper: the law that clients already use, proved in both versions. For a predicate that a specification reads: an equivalence, or a specification reviewed anew. “It still compiles” isn't a reason |
| J6 | Exactness | Where the judge says “the same”, it has compared the declarations themselves and not their fingerprints |
| J7 | Three numbers, kept apart | The 609 changed definitions, the 16,163 statements that reach one, and the 183 of the independent review, each with its definition |
| J8 | What this decides | Nothing. Both arms are run again on the actual port when there is one, and Tim decides |

## Tests

| Id | Test |
| --- | --- |
| T1 | A module left out of the candidate; out of the baseline; out of both. A module of ours with a reserved name. Each refused |
| T2 | A type `Token` with one constructor and `theorem idToken (x : Token) : x = x := rfl`; the candidate adds a second constructor. The theorem is marked for review |
| T3 | Constructors exchanged; an index changed; a rule of a recursor changed; a type added to a mutual group |
| T4 | An approved change, and then another one under the same name: refused |
| T5 | Two declarations with one fingerprint, by a planted weak fingerprint: told apart where the claim is “the same” |

## Acceptance criteria

1. The result of step I17D is the same: roots, budget and residue on both versions.
2. Each of T1 to T5 fails on the judge as it was, or the report says why not.

## Part 4, only if the others are done

On 4.38.0-rc2, 53 declarations gain `propext`, 51 of them by `Nat.succ_ne_zero`: a proof of our own that constructors differ, at the place that they share. The two others (`userName`, `isGateConst`) go through Lean's `privateToUserName?`, and need a small reader of private names of our own. The registration check learns the generated `congr_eq_1`, the message controls are switched on again, and the changed reason of `V10Tests.mutDigit` is explained. The readers of JSON and the sorts stay as they are until somebody writes down what their clients observe: keys that occur twice, empty and broken objects, ties, stability, and the order of messages.

## Out of scope

Moving the pin; a rule in L13; any contact with Lean's maintainers.

## What to report back

`doc/reports/REPORT-I17E.md`, `doc/trace/I17E.md`.
