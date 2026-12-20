# Report: step U2 (the readable graph: numerals, and a private unknown)

20 December 2026 · brief: `doc/TASK-U2.md` (PR 233) · design: `doc/DESIGN.md` Q26, D41 (not edited) · code: `Cleap/Bridge/GraphRead.lean` (section "Step U2", `PD.suc`), `Cleap/Bridge/GraphGen.lean` (`readBody`, `emitGraphIff`, `emitReadNat`) · tests: `Cleap/Bridge/U2Tests.lean` (new), re-pinned messages in `G1Query`, `G2Query`, `G3Query`, `G5Query`, `U1Tests`, `NEG4Tests`, `E5Registration` · trace: `doc/trace/U2.md` · Fable reviewed the four deviations below on 20 December and accepted all of them, with no escalation (`/mnt/project-files/u2/fable-ruling.md`).

**Status: U2.1 to U2.4 complete; E1 to E4 proved; T1 to T4 pinned; U2.5 (wanted) not started.** The milestone query `ms` (public `x`, private `y`, `x ≤ y`, `y ≤ 3`, returning `y`) gets the generated `ms.graph_iff : ∀ x v : Nat, selGraph ms.sel ms.body (ofNat x, ()) (ofNat v) ↔ x ≤ v ∧ v ≤ 3`, with `ms.soundAtRead` and `ms.coversAtRead`. Axioms: `propext`, `Quot.sound` at most. The build (`--wfail`), the audit, inventory, coverage and the scripts pass.

## 1. Design findings

**F1. D5's forward direction needed only monotonicity and a total extension.** `let y := free; t` derives `v` exactly when `t` does with some *number* bound to `y` (`let_free_iff_nat`). Forward: from the approximant `u` the derivation used, take any total `w ⊒ u` (`Val.exists_total_ext`: every source type has a total value, so `⊥` extends) and move the derivation up by R4 (`Derives.env_mono`). Back: `free` derives `w`. No premise on `v`, on the body, or on totality of the result: the brief's "for a total result" isn't needed. So the source semantics needed nothing new.

**F2. D3 by a larger `PD`, not a premise.** `PD.suc : PD .nat → PD .nat` stands for the successor of a non-number (`succ ⊥`, …); `PD.succD` maps `num n` to `num (n+1)` and anything else to `suc`. `derives_iff_dev` then holds for `succ` with no premise. `PD` is no longer canonical (`.suc (.num n)` and `.num (n+1)` encode alike), which is harmless: every use goes through `enc`, `num?` or `full`.

**F3. D6 is the one-point rule.** When the result is the private unknown, `(∃ y, P₁ y ∧ … ∧ v = y) ↔ P₁ v ∧ …` (`point_elim`) removes it whatever the atoms; no bound-specific recogniser is needed. Elimination applies only when the result type is a number, and the statement is then on numbers (`v : Nat`). Outside the shape the existential form `selGraph … v ↔ ∃ y : Nat, … ∧ v = Val.ofNat r` is emitted, and the report labels it.

**F4. The read claims on numbers.** The equivalence on numbers says nothing about values that are not numerals, so `q.soundAtRead` concludes `∃ n, v = Val.ofNat n ∧ R n` (`read_sound_nat`: graph values are total). `q.coversAtRead` is the coverage claim at `v := Val.ofNat n` under `R n`.

**F5. The reader, item by item.** U1's `readGuards` read `guards cs r` in one step. U2's bodies interleave guards with bindings of values (`let t := succ x; atom!(t ≤ 5) &> t`), so the generator now proves `TRead` step by step (`read_guard`, `read_let` by `Iff.rfl`, `read_leaf`). `readGuards` stays, unused by the generator.

**F6. Many existing queries are now read.** Twenty-two queries in the test modules that reported `graph_iff: not generated (a private unknown …)` or `(… succ)` now get `q.graph_iff` and the read claims, for example U1's `relW` (`x + 1 ≤ y ∧ v = x + y`) and G1's `succFree` (`v = x + 1`). These are additions; their pinned messages were re-pinned.

## 2. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| D1 | Kept: evaluation over approximations; the recogniser refuses by name before `dev`'s default case is reached | `readItemsF`, `readResultF` |
| D2, U2.1 | Done: `dev nzero = num 0`; numerals in results print as literals (`Val.ofNat 3`); numerals in atoms were already constants | `numRes` |
| D3, U2.2 | Done, by a larger `PD` (F2) | `succNum` (`v = Val.ofNat (y + 2)`), `succBound` (`x + 1 ≤ 5 ∧ v = Val.ofNat (x + 1)`) |
| D4 | Kept: no `free` in `dev`; T2 refutes a single approximant | `no_free_dev` |
| D5, E2 | Done, both directions as lemmas (F1) | `free_fwd`, `free_back`, `let_free_iff_nat`, `read_free` |
| D6, E3, E4 | Done (F3) | `ms.graph_iff`, `leU2.graph_iff`, `onlyPriv` (`↔ True`) |
| D7 | Done (F4); `q.soundAt`, `q.coversAt` unchanged | `ms.soundAtRead`, `ms.coversAtRead` |
| D8 | The private binder's name is the user's (`y`), the value binder avoids it | statements in `U2Tests` |
| D9 | Recursion out (G1's `dblFree` still refused, `recNat`) | `G1Query` |
| T1 | The scratch `succZ` loses `succ ⊥`; `dev` keeps it; a binding of a guarded term is refused by name | `succZ_loses`, `bindGuard` |
| T2 | Refuted at `x = 2` by the answers 2 and 3 | `no_free_dev` |
| T3 | `twoCoef` (unknown not returned, coefficients 2 and 3): existential form, labelled; `twoPriv`: refused by name | `U2Tests` |
| T4 | `withChoice`: refused, `soundAt` over the source term, no `graph_iff` or `soundAtRead` | `U2Tests` |
| T5 | The two pages are byte-identical; U1's tests pass except `relW`'s two messages, re-pinned (§4) | `git diff` |
| Criterion 1 | `propext`, `Quot.sound` | pins in `U2Tests` |
| Criterion 2 | Every walk in the reader refuses at fuel 0; U1's `peelGuardsF`, which returned the body at fuel 0, is gone | `GraphGen.lean` |
| Registration, rollback | Fixtures for the three commands on `regM` | `U2Tests` |

## 3. Proposals for `doc/DESIGN.md`, and U1's estimates against what these took

- **P1.** Record under Q26/L17: the readable fragment now covers numerals, the successor, local bindings of values, and one private number unknown (existential, or removed by the one-point rule when it is the result); the D5 lemma and its proof by R4 (F1).
- **P2.** Next shapes for D6: a result `succ^k y` (`v = y + k`, elimination by `v ≥ k`), and an equality atom that fixes a non-returned unknown (`y = e` substitutes `e`). Both are one law each.
- **P3.** The pair route could use the same reader for a private pair unknown (`read_free` for `.pair`, with two `Nat` witnesses).

**U1's estimates (REPORT-U1 §3, V5) against this step.** (a) Numerals and `succ`, estimated half a day: one constructor of `PD`, three cases of `dev`/`derives_iff_dev`, two of the result reader. It took about that. The larger cost was the item-by-item reader (F5), which U1's estimate didn't foresee, because a successor operand of an atom is bound by `let`. (c) A private unknown, estimated one to two days: the lemma (F1) was short, and the one-point rule (F3) made the readable statement a conjunction again. The work was smaller than estimated; the re-pins of 22 existing queries (F6) were most of the remaining effort. (b) A case on a public number was not attempted (U2.5).

## 4. Brief and design disagreements, and choices

- **T1 (succ on a private unknown refused by name).** Under D5 the unknown is read as a number, so `succ y` is read (`succPriv`: `∃ y, x ≤ y ∧ v = Val.ofNat (y + 1)`). T1's refusal followed from the premise form of D3 only. Replaced by the refusal of a binding of a guarded term (`bindGuard`). Fable accepted it.
- **D6 (bounds only).** The one-point rule applies whatever the atoms (F3). Fable accepted it.
- **T5 ("U1's tests unchanged").** U1's T5 pinned `relW` as outside the fragment, which is exactly the shape U2 reads; its two messages are re-pinned (`relW.graph_iff` and `relW.soundAtRead` added), and its statement pin is unchanged. Fable accepted following the step's goal.
- **Choice: the statement on numbers when eliminated, `Val` otherwise** (F3, F4). The report line labels which form was emitted.
- **Choice: the private unknown must come first** in the opened body (G5's shape). A `free` after a guard or binding is refused by name (`NEG4Tests.guarded` now gives that reason).
- **Choice: `readGuards` kept** in `GraphRead` as a library theorem, unused by the generator.
- **Integration rules.** The trace entry is `doc/trace/U2.md`. After merging `main` (I1), the `AuditAll` and `E4Boundary` pins are `main`'s verdicts.
