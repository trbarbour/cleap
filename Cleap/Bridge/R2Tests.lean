import Cleap.Bridge.R1Tests
import Cleap.Bridge.AbsTests

/-!
# Cleap.Bridge.R2Tests: the negative request meets the certificate trees (step R2)

doc/TASK-R2.md tests T1–T8; Fable's ruling 1 on R2 (`/mnt/project-files/r2/fable-ruling.md`).

* **T1** The pair of two failures: A1's checker returns the left certificate; the old global
  answer filtered by `[pairSnd]` is empty (`t1_oldFilter`); the table search returns the enabled
  root each time, in either order; all names lists both.
* **T2** Nested pairs of failures, with many valid trees for one root: one tree, and the counted
  search visits a pinned number of subterms (also on A1's largest tests).
* **T3** A root disabled in the table and used inside an enabled root's subproof: certified, and
  the message names the library use (B3).
* **T4** A user checker with knowledge not supplied and an independent refutation: "output
  excluded, rule applicability unknown", never "no rule applies" (B8).
* **T5** B9's fixture rule of scope "this value excluded": certified, worded so, never "no result";
  at the same input a total value is derived.
* **T6** A non-total input: B11's two wordings, with and without the capability; an attainable
  input with an empty graph: neither.
* **T7** `#logic_neg_table` after the graph (and its record) is rolled back by an injected failure:
  refused by name; after the retry, accepted.
* **T8** R1's four faults, with their outcomes (`Cleap/Bridge/R1Tests.lean`).
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.AbsRules
open Cleap.Bridge.NegTable
open Cleap.Bridge.G4Tutorial
open Cleap.Bridge.R1Client

namespace Cleap.Bridge.R2Tests

/-! ## T1: a table selects roots -/

/-- The pair of two failures. -/
abbrev ff : Tm [] (.pair .nat .nat) := .pair .failed .failed

/-- A1's checker returns the left certificate. -/
theorem t1_absCert : absCert? (Γ := []) .nil ff = some (.pairFst .fail) := rfl

/-- The right one is valid. -/
theorem t1_right_valid : AbsRuleA (.pairSnd .fail) (Γ := []) .nil ff := .pairSnd .fail

/-- **The old filter** (R1's `onTable`: one global answer, then the table): with only `pairSnd`
enabled, nothing. -/
theorem t1_oldFilter : (absCert? (Γ := []) .nil ff).filter (·.root ∈ [Root.pairSnd]) = none := rfl

theorem t1_snd : searchT [.pairSnd] (Γ := []) .nil ff = some (.pairSnd .fail) := rfl
theorem t1_fst : searchT [.pairFst] (Γ := []) .nil ff = some (.pairFst .fail) := rfl
theorem t1_snd_fst : searchT [.pairSnd, .pairFst] (Γ := []) .nil ff = some (.pairSnd .fail) := rfl
theorem t1_fst_snd : searchT [.pairFst, .pairSnd] (Γ := []) .nil ff = some (.pairFst .fail) := rfl

/-- All names (B4): both roots, one tree each, in table order. -/
theorem t1_all : listT [.pairSnd, .pairFst] (Γ := []) .nil ff = [.pairSnd .fail, .pairFst .fail] := rfl

/-- C2 at this input: `pairSnd` is listed, and some admissible certificate has that root. -/
example : Root.pairSnd ∈ (listT [.pairSnd, .pairFst] (Γ := []) .nil ff).map Cert.root :=
  listT_iff.mpr ⟨by decide, _, rfl, .pairSnd .fail⟩

/-! ## T2: many trees for one root; bounded work -/

/-- Nested pairs of failures, depth 3: every leaf fails, so each pair node has two valid roots and
the trees with root `pairSnd` are many. -/
abbrev ff2 : Tm [] (.pair (.pair .nat .nat) (.pair .nat .nat)) := .pair ff ff
abbrev ff3 : Tm [] (.pair (.pair (.pair .nat .nat) (.pair .nat .nat))
    (.pair (.pair .nat .nat) (.pair .nat .nat))) := .pair ff2 ff2

/-- One tree with root `pairSnd`, whose subproof is the first the search finds. -/
theorem t2_one : searchT [.pairSnd] (Γ := []) .nil ff3 = some (.pairSnd (.pairFst (.pairFst .fail))) :=
  rfl

/-- **Bounded work**: the search visits 4 subterms of the 15 (the spine of first components); it does
not enumerate the trees. -/
theorem t2_count : admCertN (Γ := []) .nil ff3 = (some (.pairFst (.pairFst (.pairFst .fail))), 4) := rfl

/-- On A1's largest tests: the private binding with two atoms (`outer`), one visit; a choice of
two absences, three. -/
theorem t2_count_A1 :
    (admCertN (.cons (Val.ofNat 5) .nil) Cleap.Bridge.AbsTests.outer).2 = 1 ∧
    (admCertN (Γ := [.nat]) (.cons (Val.ofNat 0) .nil)
      (.choice (Cleap.Bridge.AbsTests.c3 Cleap.Bridge.AbsTests.gen) .failed)).2 = 3 :=
  ⟨rfl, rfl⟩

/-- The counted search agrees with the search. -/
example : (admCertN (Γ := []) .nil ff3).1 = admCert? .nil ff3 := admCertN_fst _ _

/-! ## T3: a root disabled in the table, used inside a subproof (B3) -/

/-- A pair whose first component is a guard with a false atom. -/
abbrev gp : Tm [.nat] (.pair .nat .nat) :=
  .pair (.guard (.atom .le [(1, .here)] 0) (.var .here)) (.var .here)

/-- With only `pairFst` enabled, certified; the subproof uses `guardAtom`, which is not enabled. -/
theorem t3_tree : searchT [.pairFst] (.cons (Val.ofNat 3) .nil) gp = some (.pairFst .guardAtom) := rfl

/-- `guardAtom` alone does not apply at the root. -/
theorem t3_root : searchT [.guardAtom] (.cons (Val.ofNat 3) .nil) gp = none := rfl

/--
info: "certified: no result at this input, by the rule pairFst (tree pairFst(guardAtom); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardAtom (a table selects roots; subproofs come from the library)"
-/
#guard_msgs in
#eval Status.render Cleap.Bridge.AbsCases.libX [Cleap.Bridge.AbsCases.RootX.pairFst]
  (.certified (Cleap.Bridge.AbsCases.CertX.pairFst .guardAtom) .notAsked)

/-! ## T4: knowledge not supplied, with an independent refutation (B8) -/

/-- The user checker of R1's T6 (`onlyAtom`, knowledge not supplied) and the user's refutation of
`(2, 8)` at `(2, 7)`: "output excluded, rule applicability unknown". -/
theorem t4 : (Cleap.Bridge.R1Tests.qt6.reply Cleap.Bridge.R1Tests.req6d Cleap.Bridge.R1Tests.round6).outcome.status
    = .excludedUnknown ⟨"a supplied checker", none⟩ := by decide +kernel

/-- Never "no rule applies". -/
theorem t4_not_noRule :
    (Cleap.Bridge.R1Tests.qt6.reply Cleap.Bridge.R1Tests.req6d Cleap.Bridge.R1Tests.round6).outcome.status
      ≠ .noRule := by decide +kernel

/--
info: excluded: output excluded by a direct refutation, proved independently; rule applicability unknown (the checker's knowledge of the table is not supplied)
searches of the table not exact at this input: not reported by the checker (checker: a supplied checker)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show Cleap.Bridge.R1Tests.qt6.reply Cleap.Bridge.R1Tests.req6d Cleap.Bridge.R1Tests.round6

/-! ## T5: a scheme of scope "this value excluded" (B9) -/

/-- The fixture rule: a guard in front of a variable excludes every total value other than the
variable's. -/
def guardVar {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .guard _ (.var x), v => decide (v ≠ ρ.get x)
  | _, _ => false

theorem guardVar_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : guardVar ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold guardVar at h
  split at h
  · rename_i x
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, hx⟩
    · exact nomatch hv
    · exact (of_decide_eq_true h) (Cleap.Source.Total.le_eq hv (Derives.var_iff.mp hx))
  · cases h

/-- **The fixture library**: one scheme, of scope `valueExcluded`. -/
def libV : RuleLib where
  Root := Unit
  Cert := Unit
  root := id
  roots _ := [()]
  label _ := "guardVar"
  text _ := "guardVar"
  scope _ := .valueExcluded
  Adm _ ρ e v := guardVar ρ e v = true
  excl h hv := guardVar_excl h hv
  noResult h := absurd h (by decide)

instance : DecidableEq libV.Cert := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq libV.Root := inferInstanceAs (DecidableEq Unit)

/-- Its one root, as a root of the library (its type decides membership in a table). -/
def rootV : libV.Root := ()

/-- Its checker. -/
def ckV : TableChecker libV :=
  .ofCheck (fun tbl ρ e v => if rootV ∈ tbl.names ∧ guardVar ρ e v = true then some () else none)
    (fun h => by
      split at h
      · rename_i hc; cases h; exact hc
      · cases h)
    (Cleap.Bridge.NegTable.AbsenceSearch.none libV (fun _ h => nomatch h))

/-- The fixture's table. -/
def tblV : Table libV.Root := ⟨[()], by decide⟩

/-- At `(2, 7)`, `(2, 8)` is excluded by the fixture rule. -/
theorem t5 : (reply ckV qa.negQuery tblV req28 round1).outcome.status = .certified () .notAsked := by
  decide +kernel

/-- At the same input a total value is derived (`(2, 7)`): "no result" would be false. -/
theorem t5_result : Derives (.cons (.pair (.ofNat 2) (.ofNat 7)) .nil) qa.negQuery.body
    (.pair (.ofNat 2) (.ofNat 7) : Val (.pair .nat .nat)) :=
  ((qa.graph_iff 2 7 _).mpr ⟨by decide, rfl⟩).2

/--
info: "certified: this value is excluded, by the rule guardVar (tree guardVar; witnessed at the canonical valuation of the input)"
-/
#guard_msgs in
#eval Status.render libV [()] (.certified () .notAsked)

/-! ## T6: a non-total input, with and without the capability (B10, B11) -/

/-- The same query, with the binder's capability not supplied. -/
noncomputable def qaNoCap : NegQuery [.pair .nat .nat] (.pair .nat .nat) :=
  { qa.negQuery with exhaustive := none }

/-- With the capability (the generated query): "no valuation of the domain has this input". -/
theorem t6_with : (qa.reply Cleap.Bridge.R1Tests.reqBot round1).outcome.status = .unattainable := by
  decide +kernel

/-- Without it: "the input is not total". -/
theorem t6_without :
    (reply qa.negChecker qaNoCap qa.negTable ⟨(.pair .bot (.ofNat 7)), (.pair (.ofNat 0) (.ofNat 7)),
      Total.pair (Total.ofNat 0) (Total.ofNat 7), none, false⟩ round1).outcome.status = .notTotal := by
  decide +kernel

/-- An attainable input whose graph is empty (`(0, 7)`: `1 ≤ 0` fails) is neither. -/
theorem t6_attainable : (qa.reply req07 round1).outcome.status = .certified (.inl .guardProjAtom) .notAsked := by
  decide +kernel

/-- **C3 for the generated query**: an input is total exactly when a valuation of the domain decodes
to it. -/
theorem c3 (u : Val (.pair .nat .nat)) :
    Total u ↔ ∃ σ, qa.negQuery.dom σ ∧ qa.negQuery.env 0 σ = .cons u .nil :=
  qa.negQuery.total_iff (NegQuery.ofBinder_exhaustive _ (Cleap.Bridge.Graph.pairB_exhaustive _)) u

/--
info: "unattainable: the input is not total; nothing is offered"
-/
#guard_msgs in
#eval Status.render Cleap.Bridge.AbsCases.libX []
  (.notTotal : Status Cleap.Bridge.AbsCases.CertX Cleap.Bridge.AbsCases.RootX)

/-! ## T7: the graph's record rolled back by an injected failure -/

@[logic] def qz : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

#logic_pair_source qz

-- Before any graph request there is no record (nor after one that fails, below):
-- `#logic_neg_table` is refused by name.
/--
error: #logic_neg_table: `Cleap.Bridge.R2Tests.qz` has no graph: run `#logic_graph Cleap.Bridge.R2Tests.qz public …` first (the negative request reads one public pair, the route of step G4, or one public number, step M1)
-/
#guard_msgs in
#logic_neg_table qz rules [guardProjAtom]

-- The graph request with an injected failure after its own work leaves nothing, the record
-- included ("no extension entry"); the retry under the same names succeeds and writes it.
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 13 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph qz public p

-- The request itself (the rollback test keeps nothing), then the table: accepted.
#guard_msgs (drop info) in
#logic_graph qz public p

#guard_msgs (drop info) in
#logic_neg_table qz rules [guardProjAtom]

example : (Cleap.Bridge.GraphGenPair.pairRecord `Cleap.Bridge.R2Tests.qz).real =
  `Cleap.Bridge.R2Tests.qz.real := rfl

/-! ## T8: R1's four faults -/

/-- **T8**: a mislabelled checker is refused (R1Tests, `qt1`); a foreign cut is not among an answer's
cuts (`t2_foreign`); an unattainable residual is never certified (`t3`, now worded with the
capability); a checker whose knowledge is not supplied never says "no rule applies" (`t6`). -/
theorem t8 :
    (⟨.budget, 1, none⟩ : KicsLean.Graph.CutEvent) ∉ (qa.reply req07 noNodes).cuts ∧
    (qa.reply Cleap.Bridge.R1Tests.reqBot round1).outcome.status = .unattainable ∧
    (Cleap.Bridge.R1Tests.qt6.reply Cleap.Bridge.R1Tests.req6 Cleap.Bridge.R1Tests.round6).outcome.status
      = .noCertificate ⟨"a supplied checker", none⟩ :=
  ⟨Cleap.Bridge.R1Tests.t2_foreign, Cleap.Bridge.R1Tests.t3, Cleap.Bridge.R1Tests.t6⟩

/-! ## T9: a listing is labelled by its exactness (B4, C2) -/

/-- At `(0, 7)`, all names asked for. -/
def req07all : Request qa.negQuery.body :=
  .make (.pair (.ofNat 0) (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7)) (listAll := true)

/-- The generated checker's listing is exact: labelled exact. -/
theorem t9_exact : (qa.reply req07all round1).outcome.status
    = .certified (.inl .guardProjAtom) (.exact [.inl .guardProjAtom]) := by
  decide +kernel

/-- The fixture checker (`ofCheck`) lists its one answer, not exactly: labelled inexact. -/
theorem t9_inexact : (reply ckV qa.negQuery tblV
    { req28 with listAll := true } round1).outcome.status = .certified () (.inexact [()]) := by
  decide +kernel

/--
info: "certified: this value is excluded, by the rule guardVar (tree guardVar; witnessed at the canonical valuation of the input)\nrules of the table found to apply (inexact listing: the checker's listing is not exact, other rules may apply): guardVar"
-/
#guard_msgs in
#eval Status.render libV [()] (.certified () (.inexact [()]))

/--
info: certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; witnessed at the canonical valuation of the input)
rules of the table that apply (exact listing): guardProjAtom
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show qa.reply req07all round1

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.AbsRules.searchT_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms searchT_none
/--
info: 'Cleap.Bridge.AbsRules.listT_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms listT_iff
/--
info: 'Cleap.Bridge.R2Tests.c3' depends on axioms: [propext]
-/
#guard_msgs in #print axioms c3
/--
info: 'Cleap.Bridge.R2Tests.t5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t5

end Cleap.Bridge.R2Tests
