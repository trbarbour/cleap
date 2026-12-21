# Report: step M4 (the acceptance test: a result that varies with the public input)

21 December 2026 · brief: `doc/TASK-M4.md` (PR 277) · design: `doc/DESIGN.md` (not edited) · client: `Cleap/Bridge/M4Client.lean` (new, 75 lines) · tests: `Cleap/Bridge/M4Tests.lean` (new) · trace: `doc/trace/M4.md` · Fable's ruling 1 on M4 (no escalation).

**Status: M4.1 to M4.4 complete; H1 to H4 hold (H1, H3 generated); T1 to T8 pass, with the mutant and the readers' agreement.**
- **Generators changed: yes.** The missing rule was the offset law with a public `k` (X7), in four readers; see F1.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M4Tests`. The new reader theorems (`img?_out`, `reason_noPreimage_iff`, `derives_iff_dev`) use `propext` alone.
- **Earlier tests:** no existing status pin changed. What changed in M1 to M3 and the U2, U3, G5 to G7 and E11 tests is message text: X1's wording, the new reason lines, the new existence lines, and the declaration counts.
- **The client** imports `GraphGenPair`, `NegTableGen` and `Cleap.Std.Add` only, and writes no witness, reply or certificate by hand.

## 1. Design findings

**F1. X7 needed the offset law in four places; the law itself already existed.** U3's `shift_elim` is stated for any `k : Nat`, so the graph instantiates it at the public `lo` (the ruling's step). What was missing was the *reading* of `Tm.add R (var x)`, which is `recNat R (var x) (succ #0)`:

| Reader | Change | Applicability (syntactic) | Decision (at a total environment) |
| --- | --- | --- | --- |
| Graph fragment (`GraphRead`) | `Tm.det` and `dev` read `recNat R z (succ #0)`; `PD.addD` (two numbers add as `a + b`; otherwise `a` successors on `z`); `derives_iff_dev` extended (`iter_add_dev`) | step `succ #0` | by the approximants |
| Graph statement (`GraphGen`) | `readResult` reads addition; new form `offset k` when the result is `y + k` with `k` free of `y` (`offsetOf`) | `offsetOf` | `shift_elim` at `k` |
| Value reader (`ValRule.img?`) | takes a lookup of public values (`Pub`); `R + x` with `x` public and holding a numeral | lookup returns `some` | numerals: below `n` outside, else peel `n` |
| Witness (`WitnessLaw.resVal`, `pureRes`) | `R + x` with `x` public (`isThere`), at numerals only | `pureRes isThere` | `add_derives` |

The rule is general: any result `R + x` with `R` in the grammar and `x` a public variable. `Tm.addM`, whose step drops the successor, is read by none of the four (the mutant test). `y + y` is read by none as an offset: the value reader and the witness refuse it (the base is the private binder), and the graph reads it only in the existential form, since `offsetOf` needs a base free of `y` (the agreement test).

**F2. A side effect of F1: existing additions get a graph.** E11's `plus` (`x + y`, recursion on the public `x`) now has a `graph_iff` in the existential form. `G1Query.dblFree` (a non-successor step) is refused with the new, more precise reason.

**F3. Readable existence is generated where the private unknown has interval guards (X5).** `q.exists_iff` says a result exists exactly when the guards hold at the selection law's lower endpoint. `q.endpoint_mem` says the result there is one.
- **Generated for:** every number form (point, shift, offset) whose guards on `y` are lower bounds `L ≤ y` or upper bounds `y ≤ U`.
- **The endpoint:** the largest lower bound. With one lower bound, its own conjunct `L ≤ L` is dropped, so the client reads `lo ≤ hi` exactly (H3).
- **The proof:** from `q.graph_iff` by `omega`, on atoms only (`and_intros` first). On an `↔` or a conjunction goal, `omega`'s proof uses `Classical.choice`.

This adds two declarations to every such client (M1 to M3, U2, U3, G5 to G7), and their registration pins show them.

**F4. Reasons are data, read by the rules' own reader (X2, X3).**
- `ImgRes.outside` carries an `OutWhy`: `below n` (every result is at least `n`) or `only w` (the one result is `w`). `img?_out` proves the bound: the value violates it, and every total result satisfies it.
- `reason` returns "no preimage" with that bound, or "the one preimage `u` fails guard `g`" with the atom at the environment's values.
- **Agreement with the rules:** "no preimage" exactly when `outsideImage` applies (`reason_noPreimage_iff`). "Fails" implies `valueGuard` applies and `outsideImage` doesn't (`reason_preimageFails`), and the converse holds (`preimageFails_of_valGuard`).
- `#logic_neg_show` prints a `reason:` line under a value-rule certificate and confirms it in the kernel.
- `ValCert`, `ValRoot`, `Pre`, the libraries, the checker and the statements of `pre?_sound`, `witness?_sound` and `witness?_complete` are unchanged.

**F5. M4.2 (X4) needed only a non-`let` case.** `outImage` reads a body with no private binder through the same reader, with every variable public. So `twoPub` from R4 now gets value rules (R4Tests repinned: its message line is gone). T6's `retLo` excludes 3 at `(2, 4)` with the reason "the one result at this input is 2".

**F6. The non-injective case (M4.4, X10).**
- **The recursive maximum is refused.** It is refused by the source reading, not by the value rules: `source%` says "the recursive call must be on the predecessor, with the other parameters unchanged" (`maxLoRec`).
- **The choice-based maximum reads nothing.** `maxLo` computes `max y lo` by choice and gets no `graph_iff` (a `choice` result). Its value rules read nothing, and the command says so by name. At `(2, 4)` the value 1, which is no result, is answered `noRule`, with no reason (`t7`).
- **What a reason would have to carry.** At the value `lo`, every `y ≤ lo` is a preimage, so one point no longer suffices. The reason would need the whole fibre as data (an interval of `y`) and, for "every preimage fails", a guard failing on each part of it. The reader would return a set-valued `ImgRes`, such as a `Lin` interval, and `pre?_sound` would quantify over that set.

## 2. What the replies say now (T1, at `(2, 4)`, full run)

| Request | Status | Reason |
| --- | --- | --- |
| `any` | has a result: 4 (generated: the result at the lower endpoint of the private unknown's interval) | none |
| `value 1` | certified by `outsideImage` | no preimage: every result at this input is at least 2 |
| `value 2` | certified by `valueGuard` | the one preimage 0 of the private unknown fails guard 1: 2 - 0 ≤ 0 (the sum is 2) is false |
| `value 4`, `value 6` | unanswered: no rule applies (they are results; `coversAtRead`) | none |
| `value 7` | certified by `valueGuard` | the one preimage 5 fails guard 2: 5 - 4 ≤ 0 (the sum is 1) is false |

The atom is printed as stored: `lo ≤ y` is `lo - y ≤ 0`, so the values appear in that order. At budget zero the outcomes are the same, and the cut is printed beside them (T5).

## 3. X8: the image conjunct

`x8`: `(lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi) ↔ (lo ≤ v - lo ∧ v - lo ≤ hi)`. The conjunct is implied here, and it is kept: it makes `v - lo` the preimage, and it is the evidence behind the reason "below the image".

## 4. Disagreements with the brief and choices made

- **Brief disagreements** (recorded per the ruling):
  - The brief names `Cleap/Meta/GraphGen.lean`; the generator is `Cleap/Bridge/GraphGen.lean`.
  - Acceptance criterion 1 ("no change under `Cleap/Meta/`") holds trivially: nothing under `Cleap/Meta/` changed.
- **A module the brief doesn't name:** `Cleap/Bridge/GraphRead.lean`. The graph's proof reads results through `dev`, so the addition case had to go there. This is not on the ruling's stop list (Keys, Connect, Lift, Capability, frozen statements, ValCert, checker fields).
- **Choice: the shared recogniser is three recognisers and a test** (the ruling's alternative). The value reader and the witness decide the base by a lookup of public variables. The graph decides it by `offsetOf`. `agree_value`, `agree_witness` and `agree_graph` pin their agreement on `y + lo`, `y + y` and the mutant.
- **Choice: two existence declarations.** `exists_iff` and `endpoint_mem` (the witness as a term, `lo + lo`) are generated by `#logic_graph`, beside `graph_iff`. H3's `2 * lo` is restated by hand (`h3_witness`).
- **Lesson, recorded in the code:** a definition or proof by recursion over the fixed index `PD .nat` compiles by well-founded recursion. The audit refuses that, so `PD.addD` is written over any index and `iter_add_dev` is proved by the recursor.

## 5. The next test's first obstacle

A result with two private unknowns, `y₁ + y₂` (G10's binders), is the natural next shape. Its first obstacle is the value reader: `img?` reads one private binder, so the preimage of `v` under `y₁ + y₂` is a line, not a point. That is the same set-valued `ImgRes` that F6 needs for `max`. The graph reads the addition already (F1): it would produce the nested existential form.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | Name the variables in the atom of a reason (`lo - y ≤ 0` as `lo ≤ y` at `lo = 2, y = 0`). The binder names are in the graph record; the reason has only positions. |
| P2 | A set-valued `ImgRes` (a `Lin` interval of preimages) for "every preimage fails" (X3's third kind): it serves both `max` (F6) and `y₁ + y₂` (§5). |
| P3 | Let `exists_iff` cover guards with several lower bounds as a readable `max`, and state it on the selection record so that `#logic_neg_table` can cite it beside the executable witness. |
