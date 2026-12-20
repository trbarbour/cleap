# Report: step M3 (the acceptance test: a result that isn't the private variable)

20 December 2026 · brief: `doc/TASK-M3.md` (PR 260) · design: `doc/DESIGN.md` (not edited) · client: `Cleap/Bridge/M3Client.lean` (new, 74 lines) · tests: `Cleap/Bridge/M3Tests.lean` (new) · trace: `doc/trace/M3.md`.

**Status: M3.0 to M3.6 complete; F1 to F5 proved; T1 to T6 pass. Nothing stopped, and no generator, rule, reader or law changed.**
- Axioms are `propext` and `Quot.sound` only (pinned in `M3Tests`). `shifted.negSound` uses `propext` alone.
- M1's and M2's clients and tests are unchanged (T6).
- The client builds alone. It imports `GraphGenPair` and `NegTableGen` only and writes no witness, specification, reply or certificate by hand (N1).

## 1. Design findings

**F1. The two reasons of N4 and N5 come from two rules over one reader.** Step R4.3's image reader (`img?`, interpreted under the binder by `pre?`) reads `succ y`.
- At 0 it reads `outside`, so the root `outsideImage` excludes 0.
- At 5 it reads the one preimage `y := 4`, and the root `valueGuard` finds `y ≤ hi` false there.

The replies name the two roots, so the two reasons print differently (F3, T5). At `lo = 0` the shifted bounds alone admit 0 under truncated subtraction (`n4_bounds_admit_zero`), and the reply's reason is the image. M3 needed no new rule: R4 had already supplied both.

**F2. Every command accepted both queries as they stand (M3.0).** Five pieces were already in place:
- `#logic_graph` reads `y + 1` through step U3's shift law, with the lower bound `1 ≤ v` (N2).
- The selection record is written for every selection (R4.1).
- The witness law applies to the body, since the result reads the private unknown, and gives `lo + 1` (R4.4).
- The value rules read the image (R4.3).
- The absence rule `letFree(guardJoint)` is unchanged from M2.

T1 pins the messages on a copy (`shiftedP`).

**F3. What a reader of the client still can't tell.**
- **The witness line names the wrong thing.** It says "a witness generated from the source's selection law: the lower endpoint of the private unknown's interval", but prints 2 at `(1, 3)`. The value is the result at that endpoint (`y + 1` at `y = lo`), not the endpoint itself. The text is shared with M1's and M2's pins, so changing it would break T6; see P1.
- **The exclusions don't say why in source terms.** `valueGuard` doesn't name the preimage (4) or the guard that fails (`y ≤ hi`). `outsideImage` doesn't print the image's bound (`1 ≤ v`). The reader learns the rule, not the instance; see P2.
- **The absence takes priority over the image.** At `(3, 1)` every value request answers with absence (`letFree(guardJoint)`), even 0, which is also outside the image. That root comes first in the table, and the brief asks for absence there (N6). Which reason prints depends on table order, which the client shows but does not explain.

**F4. The next result shape worth a test is `y + lo`, a private unknown plus a public variable.**
- **The reader.** Its grammar is `y | public variable | zero | succ R`, so it has no case for a sum of two variables.
- **The shift law.** It removes a constant offset only.
- **The tests.** The query would test a reader case with an offset read from the input, the graph `lo ≤ v - lo ∧ …` with the lower bound `lo ≤ v`, and the witness `2 * lo`.
- **Not next: `max`.** Its preimage isn't a point (REPORT-R4 F1), so it would need a set-valued `ImgRes`.

## 2. T5: the replies, verbatim

Full run (`M3Client.full`). With no budget the outcomes are the same, and "cuts of the round, beside the outcome: budget cut at stage 0" is shown beside each (F5, `f5_zero`).

| Request | Reply |
| --- | --- |
| `any (0, 3)` | has a result: 1 (a witness generated from the source's selection law: the lower endpoint of the private unknown's interval; checked: a total value derived at the input) |
| `value (0, 3) 0` | certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input) |
| `value (0, 3) 5` | certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input) |
| `any (1, 3)` | has a result: 2 (a witness generated from the source's selection law: the lower endpoint of the private unknown's interval; checked: a total value derived at the input) |
| `value (1, 3) 0` | certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input) |
| `value (1, 3) 5` | certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input) |
| `any (2, 2)` | has a result: 3 (a witness generated from the source's selection law: the lower endpoint of the private unknown's interval; checked: a total value derived at the input) |
| `value (2, 2) 0` | certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input) |
| `value (2, 2) 5` | certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input) |
| `any (3, 1)` | certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library) |
| `value (3, 1) 0` | certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library) |
| `value (3, 1) 5` | certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library) |

## 3. The three-column table

| Item | Generated | Proved by hand (tests) | Proposed |
| --- | --- | --- | --- |
| N2 readable graph (F1) | `shifted.graph_iff` with `1 ≤ v` (U3's shift law); `soundAtRead`, `coversAtRead` read through it | T2: the scratch graph without `1 ≤ v` admits 0 | none |
| N3 witness (F2) | `shifted.witness?` (`lo + 1`), `shifted.witness?_complete`; replies labelled *generated* | `exists_iff` (existence iff `lo ≤ hi`), `lo_succ_mem` | P1: the witness line names the result at the endpoint; P3: generate `exists_iff` (REPORT-R4 P3) |
| N4, N5 exclusions (F3) | `outsideImage` at 0, `valueGuard` above `hi + 1`, among the table's roots | `n4_bounds_admit_zero`, `above` | P2: name the preimage and the failing guard |
| N6 absence (F4) | `letFree(guardJoint)` once; the conversion to a value request | none | none |
| N8 placement, budget (F5) | `shifted'`: the same graph and body | `f5_replies`, `f5_zero` | none |
| T3 mutants | `mutY2.graph_iff` (shift 2) | `t3` (M2's query, and `y + 2`) | none |

## 4. Deviations

- **The table enables the value roots by name.** It is `[guardAtom, letFree, valueGuard, outsideImage]`, as in R4's tests. The brief names no table. The order puts absence first (F3).
- **M3.6 is the client, written alongside M3.1 and M3.2.** All parts shipped together, so the stop order was not needed.

## 5. Proposals for Tim

| # | Proposal |
| --- | --- |
| P1 | Reword the generated-witness line to "the result at the lower endpoint of the private unknown's interval". This changes M1's and M2's pins (messages only). |
| P2 | Let the `valueGuard` reply name the preimage and the first failing guard (here `y := 4`, `y ≤ hi`), and the `outsideImage` reply name the image's bound (here `1 ≤ v`). Both are in the certificate's evaluation already. |
| P3 | Next acceptance test: `y + lo` (F4). It needs a reader case and a shift law with an offset read from the input. |
