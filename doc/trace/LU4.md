# Step LU4 (December 2026): `#logic_neg_find`, a command that asks the query instead of its table

Source: Tim's choice of 27 December 2026 on `doc/reports/REPORT-LU2.md`, section 4, and the five conditions of the review after #1033 (PR 1147, "Conditions for offering it"), C1 to C5 below. Report `doc/reports/REPORT-LU4.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `logicNegFind`, `elabLogicNegFind` | LU2 (a command of its own; `#logic_neg_show` stays as it is) | `Cleap.Tests.NegFindTests`; fixture `E5Fixtures.Find` |
| `checkedText`, `Reply.text` | C1 (say that the claim is about the query, and not the table's) | `NegFindTests`, `partBare` by both commands |
| `Outside`, `outside`, `outside_none` | C1 (all other requests keep their path, by M39's test) | the theorem; one test for each reason |
| `Shown`, `shows_sound`, `Excluded`, `excludes_sound` | C2 (the numbers and rows that are shown are in the checked statement) | `NegFindTests`, "What is shown is what was checked" |
| `Reading`, `rows`, `Target.known` | C3 (large numerals), LU2 (inputs from 10,000 fail) | `NegFindTests`, input 10^30; report, section 3 |
| `partNums`, `reads_parts`, `Reading.any`, `Reading.wanted`, `Known.total` | C3 and `REPORT-M138.md`, section 6 (a large number beside an input that isn't written as one) | `NegFindTests`, "Also beside an input" |
| `limits`, `End`, `withShare` | C3 (the whole work is bounded, and the table keeps its share) | `NegFindTests`, each limit by itself |
| `limited`, `confirms?`, `Resource` | C3 and C4 (an interruption is thrown on, a kernel limit is no refusal) | `NegFindTests`, "An interruption stops the command" |
| `Why`, `Direct`, `Reply`, `NegShow.Asked.record` | C4 (typed causes, and the table's own reply with its cuts) | `NegFindTests`, `short` reads the constructors |
| `noText`, `rowText`, `conflictText`, `privateNames` | C5, LU1 proposal 2 (quote the constraints that conflict) | `NegFindTests`, Thursday |
| `scripts/lu4` | LU2 (measure the command itself) | report, sections 2 and 3 |
