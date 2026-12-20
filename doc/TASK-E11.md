# Task brief: step E11 (the number type as an owned lift; the last constants out of the test namespaces)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on E10), `doc/reports/REPORT-E10.md` (on pull request 241), and `doc/DESIGN.md` D42, D29, Q26

## Goal and scope

**Start this step when step I5 has merged pull request 241.**

Step E10 left the number type with an interim pin on two bridge instances, and left `num` and `add` in test namespaces under a named allowance.

Parts, in stop order:

- **E11.1** `N` under the owner scan, with a contract.
- **E11.2** A designated number bridge module.
- **E11.3** `num` and `add` in the library; the allowance removed.
- **E11.4** Two registrations of a readable theorem for one query.

You may edit `Cleap/Std/` (the number owner), `Audit/`, `Cleap/Std/Contract.lean`, the sources that name the moved constants, and E10's tests. Many open branches use these names: this step merges by the procedure of `CLAUDE.md`, with step I5's standing test (consumers on `main` after the branch point, built on the combined tree).

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Ownership | `N`'s lift is listed as owned by its `Cleap/Std` module, with a contract table as the product has, and the Y7 checks. Moving instances alone doesn't do this. |
| D2 | The bridge part | One designated module of the number owner holds its instances of bridge classes; `HoleScalar` and `AtomField` on `N.L` move there. The owner's bridge part imports the bridge class, never the reverse. |
| D3 | Test instances | The three instances declared in test modules become `local`, unless the owner adopts one as canonical with its laws; say which. |
| D4 | The pin | The interim two-instance pin is dropped only after an importing client with a competing instance is refused, in both import orders. |
| D5 | `num`, `add` | Move together, to the library, with no alias left behind. Qualified names, generated names, clients' views and per-module pins are updated in the same change, and the named allowance in the public-constants audit goes with them. |
| D6 | A diamond | Two modules that each register a different readable theorem for one query, both imported: refused as ambiguous, naming both, whatever the import order. Two registrations of the same theorem: accepted once. |
| D7 | What registration authorises | A proved equivalence of the right shape. It doesn't promise that the right side is simpler or decidable. The derived read claims stay under the ordinary axiom audit. |
| D8 | Restricted walks | A traversal that completes within a declared scope establishes absence within that scope only; its message lists the dependencies it didn't expand. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | A fixture instance on `N.L` outside the owner: refused by the scan. A missing contract row: reported. |
| T2 | D4's client, both orders. |
| T3 | A minimal client that imports supported modules only, names `N`, `num`, `add` and `gn` from the library, and runs M1's commands. |
| T4 | A fixture generated statement that still reaches a test-namespace constant: the audit fails, with no allowance left to hide it. |
| T5 | D6's diamond, both orders; the same-theorem case. |
| T6 | A user registration whose right side is the left side restated: accepted (D7), and the read claims pass the axiom audit. |

## Acceptance criteria

1. No generated theorem a user reads changes its statement, apart from the homes of the moved constants.
2. The exception list and the allowance list are empty.
3. Per-module pins change only in the modules that moved declarations.

## Out of scope

Renaming namespaces to match modules. Other types' ownership.

## What to report back

`doc/reports/REPORT-E11.md`, and the entry `doc/trace/E11.md`: which test instances became canonical; every consumer the combined-tree check found; what the contract's rows for a number are.
