# Task brief: step E12 (one numeral function; an existing declaration isn't recorded again)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 4, on E11), `doc/reports/REPORT-E11.md`, and `doc/DESIGN.md` D42, D29

## Goal and scope

Step E11 left two numeral functions proved equal, a generator that records a declaration again when a second command reuses it, and an undocumented rule for naming addition in a logic body. Small, and it touches names many branches use: it merges by the procedure of `CLAUDE.md`, with the rename rule of `doc/CHECKS.md` (consumers newer than the branch point, searched before the build).

Parts, in stop order:

- **E12.1** "Declared here" against "reused here".
- **E12.2** One numeral function.
- **E12.3** Addition in logic bodies, documented.

You may edit the recording part of `Cleap/Meta/Capability.lean`, the generators' recording calls, `Audit/Coverage.lean` (tests only), `Cleap/Std/Ground.lean`, the number owner's modules, `README.md` or the user documentation for E12.3, and E11's tests.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| F1 | Two records | A generator records a declaration as generated once, in the module that declares it. A later command that finds and reuses it writes, at most, a separate *use* record. Coverage keeps counting once at the declaring module and keeps detecting conflicting profiles, as an independent check. |
| F2 | Rollback | Rolling back a consumer removes the consumer's declarations and its use records. It never removes the provider or its record. |
| F3 | One implementation | `KicsLean.num` becomes the sole numeral function **if** its equations reduce as `Cleap.Std.gn`'s do where clients rely on reduction. `Cleap.Std.gn` stays as a transparent synonym (`abbrev` or `@[reducible]`), with equation and simplification tests. If reduction differs, the step stops with the differing case and keeps both. |
| F4 | What equality doesn't give | The proof in `E11Client` justifies the mathematics. Elaboration cost, definitional reduction and generated names are tested, each on its own: a `rfl` and a `decide` that passed before, the names a generator derives from the constant, and the time of one representative client. |
| F5 | Addition | Documented: in a logic body, write `Cleap.Std.add` or open the namespace. No ordinary constant is added only so that a selective `open … (add)` works. A logic-aware alias is considered only if a client needs selective import, and then with collision and hygiene tests. |

## Theorems

None, apart from F3's synonym equations.

## Tests

| Id | Test |
| --- | --- |
| T1 | A diamond: two modules whose commands both reach one generated declaration, imported in both orders. One record, at the declaring module; coverage counts it once. |
| T2 | A second command that tries to redeclare it: refused or reused, never a second record. |
| T3 | A failure injected in the consumer after reuse: the provider and its record remain; retry succeeds. |
| T4 | F4's checks, before and after F3. |
| T5 | A logic body with `open Cleap.Std (add)`: the message says what to write (F5). |
| T6 | The rename rule: consumers on `main` newer than the branch point that name `gn` or `num`, listed and built on the combined tree. |

## Acceptance criteria

1. No generated theorem a user reads changes its statement, apart from the numeral function's name where it appears.
2. Per-module pins change only in modules whose records changed, each explained.
3. The exception and allowance lists stay empty.

## Out of scope

Renaming namespaces to match modules. A logic-aware alias.

## What to report back

`doc/reports/REPORT-E12.md`, and the entry `doc/trace/E12.md`: whether F3 went through, and the case if it didn't; what use records are read by, if anything.
