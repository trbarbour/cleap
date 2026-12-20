# Report: step U3 (the readable graph: two elimination laws, and products)

20 December 2026 · brief: `doc/TASK-U3.md` (PR 248) · design: `doc/DESIGN.md` Q26 (not edited) · code: `Cleap/Bridge/GraphRead.lean` (section "Step U3"), `Cleap/Bridge/GraphGen.lean` (`readBody`, `solvableAt`, `shiftOf`, `atomSolve`, `IffForm`, `emitGraphIff`, `graphIffLine`) · tests: `Cleap/Bridge/U3Tests.lean` (new); re-pinned messages in `U2Tests`, `G2Query`, `G3Query` · trace: `doc/trace/U3.md` · Fable ruled on the product route on 20 December, no escalation (`/mnt/project-files/u3/fable-ruling.md`).

**Status: U3.1, U3.2 and U3.3 complete; D1 to D4 proved; T1 to T4 pinned; T5 holds except one fixture (§3).** D1's query `let y := free; atom!(x ≤ y) &> y + 1` gets `graph_iff : ∀ x v : Nat, selGraph … (Val.ofNat v) ↔ 1 ≤ v ∧ x ≤ v - 1`, with `soundAtRead` and `coversAtRead`. Axioms of every generated declaration: `propext`, `Quot.sound`. Build (`--wfail`), audit, inventory, coverage (pins re-written with `--repin`: one new file) and the scripts pass.

## 1. Findings

**F1. Each case is one law, instantiated** (L6). The shift (`shift_elim`) and substitution (`subst_elim`, `subst_elim0`) are statements about `Conj`, the chain the reader already produces, so the generator's proof is `read_free`, `exists_congr` of the item-by-item chain, then the law. The only new proof about atoms is `atom_eq_solve` (and `_neg`): an equation atom whose `y` term has coefficient `1` (`-1`) reads as `y + A = B` (`y + B = A`), with `A`, `B` the other terms split by sign as `atom_eq_iff` splits them (`sumI_split`). No `omega` in the library laws: two `omega` proofs there brought `Classical.choice`, so those steps are written with `Int` lemmas.

**F2. Where a definedness premise appeared** (asked by the brief). Wherever the solved equation has terms beside `y` on `y`'s side: `y + x = 7` gives `x ≤ 7 ∧ 7 - x ≤ 2 ∧ …` (`substPrem`), and in the existing tests G3's `relWY` (`x + y = w` gives `y ≤ w ∧ w - y + 1 ≤ y ∧ …`) and G2's `succFreeY` (`y = x + 1`, `x` private, gives `1 ≤ y`). When `y` stands alone on its side (`y = x + 1`, `x + 3 = y + 1`) the substituted term is a sum of naturals and no premise is emitted (`substQ`, `substNeg`). T2 shows the premise matters: at `x = 9`, `7 - 9 ≤ 2` holds over truncated subtraction while 9 is not a result.

**F3. The product case didn't change `PD`** (asked by the brief). `PD` already had pairs. The law (`let_free_iff_pair`) needed only `free_fwd` (U2) and inversion of `Total` on a pair. The reader binds the private pair once as `SVal.pair (num p₁) (num p₂)`, so every projection reads the same two terms; sharing is structural, not checked afterwards. T4: `atom!(x + p.1 + p.2 ≤ p.1)` holds only at `x = 0`; giving the two reads of `p.1` separate witnesses admits `x = 1`.

**F4. Private pairs are on the joint route, which has no read step.** Every query with a private pair goes to the joint route by types (step G7), which doesn't call the read step (REPORT-G7 F8) and reads one guard. The joint route belongs to step G8 (G8.4, readable joint claims). Fable ruled: U3 delivers the law and the read step's pair case. D4 is shown by a test command, `#u3_read_step`. It calls the same `emitGraphIff` and `emitReadIf` the commands call, on the `q.sel` and `q.body` the joint route emitted, and it has registration and rollback fixtures. `emitReadIf` worked unchanged on the joint route's `soundAt` and `coversAt`, since they state the same `selGraph` instance. The G8 thread has been told the entry point and its restriction (number public inputs).

**F5. Three existing queries are now read more simply.** The substitution law fires on G2's `succFreeY` and G3's `relWY` (F2), and the shift law on U2's `succPriv`. These are improvements of an existing statement (the old ones were existential), not additions; their pins are re-pinned, old and new forms in the trace. Pin files under `Audit/pins` didn't change for them (same number of declarations and profiles).

## 2. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| L1, D1, U3.1 | Done; on numbers, the lower bound as the first conjunct | `shiftQ` (`1 ≤ v ∧ x ≤ v - 1`), `shift2` (`2 ≤ v ∧ 2 * (v - 2) ≤ x`) |
| L2, D2, U3.2 | Done; the equation is dropped, the other guards and the result substituted, the premise kept | `substQ` (`x + 1 ≤ 5 ∧ v = Val.ofNat x`), `substNeg`, `substPrem` |
| L3 | Refused by name in the label; existential form | `coefTwo` (`2 * y = x`), `bothSides` (`y = y + x`) |
| L4 | The numeral theorem kept: on numbers, `soundAtRead` concludes `∃ n, v = Val.ofNat n ∧ …` | `shiftQ.soundAtRead` |
| L5, D3, D4, U3.3 | Done (F3, F4) | `let_free_iff_pair`, `read_free_pair`; `pairQ.graph_iff` (`∃ p₁ p₂, x + (p₁ + p₂) ≤ p₁ ∧ v = Val.ofNat x`) |
| L6 | Laws only; the generator recognises shapes | §1 F1 |
| T1 | `v = 0` at `x = 0` is not a result; the scratch law `x ≤ v - 1` admits it | `t1_*` |
| T2 | `y` on both sides: existential, labelled; the premise in the graph | `bothSides`, `substPrem`, `t2_*` |
| T3 | L3's label and the existential form | `coefTwo` |
| T4 | Differ at `x = 1` | `t4_scratch`, `t4_graph` |
| T5 | U1 and M1 unchanged; U2 unchanged except `succPriv` (§3) | `git diff` |
| Criteria 1, 2, 3 | Met | axiom pins; no new walk; `soundAtRead`, `coversAtRead` beside `soundAt`, `coversAt` |
| Registration, rollback | `#logic_graph` on the shift and substitution forms, `#logic_graph_sound` on the substitution form, the test command | `regS`, `regE`, `regP` |

## 3. Disagreements and choices

- **T5 against D1.** U2's `succPriv` is exactly D1's query, pinned as existential. D1 is required, so it is re-pinned to the shift form (Fable: D1 wins for that fixture); U2's existential case stays covered by `twoCoef`.
- **D4 by the read step, not yet by a command** (F4, Fable's ruling). The commands' wiring is G8.4's.
- **Priority** when several laws apply: one-point, then shift, then substitution, then the existential form (Fable confirmed; small and reversible). A query with both a returned `y + k` and an equation in `y` takes the shift law; no side condition is dropped either way.
- **Forms.** Shift and one-point are stated on numbers (`v : Nat`), substitution and pairs on `Val`. The report line labels the form; for substitution it shows the solved equation (`x + y = w`), which may be the guard rearranged.
- **What L3's next case would need** (asked by the brief). A coefficient `c > 1` on `y` alone: `c * y + A = B` becomes `A ≤ B ∧ c ∣ B - A` with `y := (B - A) / c`. That is one more law, divisibility by a literal, and `Nat.div` in the statement. With `y` on both sides, the coefficients are collected first (`c₁ y + A = c₂ y + B` becomes `(c₁ - c₂) y = B - A` with a sign case). Inequalities in `y` are not equalities and need the interval reasoning of A2/A3, not substitution.
- **Pair names.** The two numbers of a private pair `p` are `p₁` and `p₂`, kept fresh against the other binders.

## 4. Proposals for `doc/DESIGN.md`

- **P1.** Record under Q26: the readable fragment now has three elimination laws for one private number unknown (one-point, shift with its lower bound, substitution with its definedness premise), each a proved law, and one private pair of numbers as two shared existentials.
- **P2.** Wire the read step into the joint route (G8.4) and retire `#u3_read_step`.
- **P3.** If L3's divisibility case is wanted, add it as one law (§3) rather than a normaliser.
