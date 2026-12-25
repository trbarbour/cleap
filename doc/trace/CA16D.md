# Step CA16D: what must survive a list query that stops early (25 December)

Source: [CA16D](../TASK-AGDA-AFTER-559.md#ca16d), and [the review](../REVIEW-AGDA-AFTER-559.md). Report [`doc/reports/REPORT-CA16D.md`](../reports/REPORT-CA16D.md). Fixed base `699aec04658327f8d84dddf9de3a7309d8aee0c6` (#559). New files only: `agda/clients/CA16D/`, `agda/test/refused/CA16D/`, `agda/caf3/inventory/CA16D.tsv`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA13G's bounded zero test and its routes | `Source.after-zero`, over `Boundary.route-of` and `verdict` | `refl`: it is `zeroAmong` and then the reading |
| A second observation of the same list after the Boolean | `ReadOn.read-on`, `resume`, for any `Observation` | Agda |
| The first element only on success | `after-zero n first-of` | `Cases.Stops`, `Bound` |
| Compared with a fresh list | `Restart.new-list≅`, `restart≅`, `as-if-new` | Agda; `Cases.TwoRoutes` |
| A sum over first routes and compatible second demands | `ReadOn.by-routes`, `part`; `Source.Reading.ways≅` | Agda |
| Final lookup agreement carried | `by-routes` and `decided-as` with equal lists; `kept-part-≈` with equal lookups | Agda; `Cases.Gap`, refused `OrderAcrossGap` |
| Order and fuel, or only a bijection | `in-order-too`, `goes-on-as-one`; `within-fuel`, `program-price`, `same-price-≈` | `Cases.Order`, `Fuel`; report, section 4 |
| A first zero with a failing tail | `zeroThenFail` | `Cases.Stops` |
| A positive head followed by zero | `laterZero` | `Cases.Stops` |
| A bound just before a zero | `justOutside` | `Cases.Bound`; refused `PastTheBound` |
| A shared choice of the first head, with a zero second | `sharedHead` | `Cases.TwoRoutes` |
| The Boolean alone, with fresh decisions, duplicates or mixes | `restart`, `restarted≅`, `restart-splits` | `too-many`, `not-one`, `by-route`; refused `RestartOnce`, `NoZeroInOne`, `RouteAlone` |
| The zero bound and constructor failure apart | `Cases.Bound` | `refl`; refused `FailureAsNo` |
| The shared observer interface isn't extended | `Observation` is imported unchanged | `git diff --stat` against the base |

## Audit record

| Path | Class | Reachable builtins and reason |
| --- | --- | --- |
| `clients/CA16D/{State,ReadOn,Fuel,Source,Restart,Cases}.agda` | Checked core, `--safe --cubical-compatible`, warnings fatal | Basic data, and through `Kics.Types` (generated numbers) and landed modules also `Reflection` with `Char`, `String`, `Float`, `Int`, `Word`. What reflection makes is checked again by Agda. No `Strict` |
| `test/refused/CA16D/*.agda` (six) | Refusals, each with an accepted twin in the file | Must not check |

No exclusions, no executable support, and no `agda/ca16d/`, since no driver or script was needed. The inventory lines are for the audit that is live in `main`. The base has no such audit.

## Decisions, and what was rejected

**The question is any observation with a yes-or-no reading of its answer.** The zero test is one case. What the proof needs is a first reading without gaps, and that premise is stated (`Front`).

**The route is shown by a second program, not by the client.** `kept` and `read-on` make the same search, so what is proved of the one holds for the other.

**A restart is given all its fuel,** so that a wrong answer can't be blamed on a cut.

**CA13I's traces are used for stopping and going on.** They are landed on the base, and a second definition would say the same.

## Left open

The hybrid search. A restart that is cut. The memory that stored traces take. Generated lists.
