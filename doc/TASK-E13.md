# Task brief: step E13 (a derived lemma has one provider; the older numeral spelling retired)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 7, E12), and `doc/DESIGN.md` D42, D29

**Near the root:** one new small module beside `Cleap/Std/`'s addition, imported only by the clients that need the lemma. No edit to a generator.

## Goal and scope

E12 records a generated name once, and its guard stops one declaration being recorded twice. It can't choose between two declarations generated independently in sibling modules: `add.toRef_rec` is derived by more than one client.

Parts, in stop order:

- **E13.1** The bridge module for addition's derived lemma.
- **E13.2** Competing providers refused, in both import orders.
- **E13.3** The older spelling (`gn`) retired, as a planned migration.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | Provider | The owner of `Cleap.Std.add` gets a small bridge module that derives `add.toRef_rec` once. Clients import it. |
| S2 | Not an umbrella | The bridge module holds this owner's derived lemmas only and is imported by those who use them. No module gathers every owner's bridges. Its downstream set is reported. |
| S3 | Competing providers | A second derivation of a name that has a provider is refused with both modules named, whichever is imported first. Tested with two scratch siblings and a third module importing them in each order. |
| S4 | Rollback | Refusing the second provider leaves the first registered (D29). |
| S5 | Migration | Every statement that spells a numeral the older way is listed first (from a run). They move in one change, with a compatibility note for clients and the rename rule applied. The definitional equality of E12 stays as a theorem. |

## Theorems

None new.

## Tests

| Id | Test |
| --- | --- |
| T1 | The clients that derived the lemma now import it; their generated statements are unchanged. |
| T2 | S3 in both orders; S4. |
| T3 | After S5: no occurrence of the older spelling outside the compatibility theorem; the audit and coverage with pins moved only for renamed statements. |

## Acceptance criteria

1. One declaration of `add.toRef_rec` in the tree.
2. The rename rule of `doc/CHECKS.md`.

## Out of scope

Bridges for other owners, unless the same duplication is found for them (list it). Native `Nat`.

## What to report back

`doc/reports/REPORT-E13.md`, and the entry `doc/trace/E13.md`: other duplicated derivations found; S5's list.
