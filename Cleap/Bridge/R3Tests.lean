import Cleap.Bridge.M1Client

/-!
# Cleap.Bridge.R3Tests: a request says which question it asks (step R3)

doc/TASK-R3.md T1 to T7, over the milestone query of step M1 (`Cleap/Bridge/M1Client.lean`) and
small terms.

* **T1.** `bounded` at 2: `any 2` has a result, witness 2; `value 2 4` is certified excluded by the
  value guard (scope *this value*); neither says "no result". At 4: `any 4` certifies absence;
  `value 4 4` is answered through the conversion (A1).
* **T2.** With the value guard and absence rules enabled, where only the value guard applies, `any 2`
  is "no rule applies", never certified by the value guard (Q3).
* **T3.** `let y := free; guard (y = 0); 1`: the value 1 is a result and is not excluded; a scratch
  rule that substitutes the output for `y` would exclude it, and its exclusion statement is false
  (Q7's premise rejects it). Kept as a regression.
* **T4.** A checker whose single search returns nothing has an empty listing (Q8, by the field).
* **T5.** A listing with two trees of one root is displayed as one line (Q9).
* **T6.** A non-total input, an attainable input with an empty graph, and a cut: three outcomes, for
  both requests (Q4).
* **T7.** The disabled-root test and the counterexample to filtering a global first success, on the
  live checker (Q11; the label-swap test is `Cleap/Bridge/R1Tests.lean` T1, through the command).
-/

open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule
open Cleap.Bridge.M1Client

namespace Cleap.Bridge.R3Tests

/-! ## T1: two questions at 2 and at 4 -/

/-- At 2: a result, with its witness; 4 is excluded, by the value guard, a rule of scope *this
value*: neither reply says "no result". -/
theorem t1_at2 : (bounded.replyAny at2 full).outcome.status = .hasResult (.ofNat 2) .supplied ∧
    (bounded.reply at2v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    libXV.scope (.inr .valueGuard) = .valueExcluded := by
  refine ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- The value request for 4 at 4. -/
def v44 : Request bounded.negQuery.body := Request.value (.ofNat 4) (.ofNat 4)

/-- At 4: absence, certified; `value 4 4` through the conversion, with the same tree (A1). -/
theorem t1_at4 : (bounded.replyAny at4 full).outcome.status = .absent (.inl (.letFree .guardJoint)) ∧
    ((bounded.replyAny at4 full).toValue v44 rfl).map (fun a => a.outcome.status) =
      some (.certified (.inl (.letFree .guardJoint)) .notAsked) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **A1 at 4**: whatever the converted answer, it has the absence answer's cuts and tree, and 4 is
excluded at 4. -/
theorem t1_sound {ans : Answer bounded.negChecker bounded.negQuery bounded.negTable v44 _ full}
    (h : (bounded.replyAny at4 full).toValue v44 rfl = some ans) :
    ans.cuts = (bounded.replyAny at4 full).cuts ∧
      ¬ Derives (.cons (.ofNat 4) .nil) bounded.negQuery.body (.ofNat 4) :=
  have ⟨hc, _, _, _, hd⟩ := AnyAnswer.toValue_sound h
  ⟨hc, hd⟩

/-- **A positive reply and a certified absence never coexist** (P4): at 2, no certificate of
absence. -/
theorem t1_coexist (A : Absent libXV bounded.negTable (.cons (.ofNat 2) .nil) bounded.negQuery.body) :
    False :=
  A.not_witness ⟨.ofNat 2, Total.ofNat 2, ((bounded.graph_iff 2 2).mpr ⟨Nat.le_refl 2, by decide⟩).2⟩

/-! ## T2: a value rule never certifies absence (Q3) -/

/-- The absence request at 2 without a witness. -/
def at2bare : AnyRequest bounded.negQuery.body := Request.any (.ofNat 2)

/-- Only the value guard applies at 2 (for 4); the absence request, with no source of witnesses
(the generic `replyAny`), is "no rule applies". Since step R4.4 the generated `bounded.replyAny`
passes the selection law's source, which finds 2 (restated: forced by S8, S9). -/
theorem t2 : (replyAny bounded.negChecker bounded.negQuery bounded.negTable at2bare full).outcome.status
      = .noRule ∧
    (bounded.reply at2v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (bounded.replyAny at2bare full).outcome.status = .hasResult (.ofNat 2) .generated := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/--
info: has a result: 2 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.replyAny at2bare full

/-- **Q3, generally**: a certified absence comes from the absence search. -/
example {ρ : KicsLean.Valuation} {A : Absent libXV bounded.negTable (.cons (.ofNat 2) .nil) bounded.negQuery.body}
    (h : replyAnyAt bounded.negChecker bounded.negQuery bounded.negTable at2bare ρ = .absent A) :
    bounded.negChecker.absent bounded.negTable (.cons (.ofNat 2) .nil) bounded.negQuery.body = some A.c :=
  (replyAnyAt_absent h).2

/-! ## T3: the result is not the private variable (Q7) -/

/-- `let y := free; guard (y = 0); 1`. -/
def t3e : Tm [] .nat := .let_ .free (.guard (.atom .eq [(1, .here)] 0) (.succ .nzero))

/-- The value 1 is a result (with `y := 0`). -/
theorem t3_result : Derives .nil t3e (.ofNat 1) :=
  .let_ (u := Val.ofNat 0) .free (.guard (.atom (s := 0) (by decide) (by decide)) (.succ .nzero))

/-- The value guard does not apply: the result is not the variable. -/
theorem t3_valGuard : valGuard .nil t3e (.ofNat 1) = false := by decide

/-- A scratch rule that substitutes the output for the private variable without Q7's premise. -/
def badGuard {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ (a := b) .free t, v => if h : b = a then chainFalse (.cons (h ▸ v) ρ) t else false
  | _, _ => false

/-- It would exclude 1 here. -/
theorem t3_bad : badGuard .nil t3e (.ofNat 1) = true := by decide

/-- **T3**: its exclusion statement is false, so it is no rule. -/
theorem t3 : ¬ ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    badGuard ρ e v = true → Total v → ¬ Derives ρ e v :=
  fun h => h t3_bad (Total.ofNat 1) t3_result

/-! ## T4: the operations of a checker cohere (Q8) -/

/-- **T4**: a single search that returns nothing beside a non-empty listing can't be built. -/
theorem t4 {L : RuleLib} (ck : TableChecker L) {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ}
    {e : Tm Γ a} {v : Val a} (h : ck.check tbl ρ e v = none) : ck.listAll tbl ρ e v = [] :=
  ck.coherent h

/-! ## T5: one line per root (Q9) -/

open Cleap.Bridge.AbsRules (Root Cert) in
/--
info: "certified: no result at this input, by the rule pairFst (tree pairFst(fail); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: fail (a table selects roots; subproofs come from the library)\nrules of the table found to apply (inexact listing: the checker's listing is not exact, other rules may apply): pairFst, pairFst"
-/
#guard_msgs in
#eval Status.render Cleap.Bridge.AbsCases.libX [Cleap.Bridge.AbsCases.RootX.pairFst]
  (.certified (Cleap.Bridge.AbsCases.CertX.pairFst .fail)
    (.inexact [Cleap.Bridge.AbsCases.CertX.pairFst .fail, Cleap.Bridge.AbsCases.CertX.pairFst .guardJoint]))

/-- The command's checker lists one tree per root (Q9). -/
example {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    ((libXVChecker.listAll tbl ρ e v).map libXV.root).Nodup :=
  TableChecker.ofRootSearch_nodup _ tbl ρ e v

/-! ## T6: three outcomes, for both requests (Q4) -/

def anyBot : AnyRequest bounded.negQuery.body := Request.any .bot
def valBot : Request bounded.negQuery.body := ⟨.bot, .ofNat 0, Total.ofNat 0, none, false⟩
def v44z : Request bounded.negQuery.body := Request.value (.ofNat 4) (.ofNat 4)

/-- A non-total input: unattainable, for both. An attainable input with an empty graph: certified,
for both. A cut: beside the outcome, for both. -/
theorem t6 : (bounded.replyAny anyBot full).outcome.status = .unattainable ∧
    (bounded.reply valBot full).outcome.status = .unattainable ∧
    (bounded.replyAny at4 full).outcome.status = .absent (.inl (.letFree .guardJoint)) ∧
    (bounded.reply v44z full).outcome.status = .certified (.inl (.letFree .guardJoint)) .notAsked ∧
    (bounded.replyAny at4 zero).cuts = [⟨.budget, 0, none⟩] ∧
    (bounded.reply v44z zero).cuts = [⟨.budget, 0, none⟩] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/--
info: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.replyAny anyBot full

/-! ## T7: the live path (Q11) -/

section T7

open Cleap.Bridge.AbsRules (Root Cert absCert?)

/-- The pair of two failures. -/
abbrev ff : Tm [] (.pair .nat .nat) := .pair .failed .failed

/-- Only the right component's rule enabled. -/
def tblSnd : Table libXV.Root := ⟨[.inl .pairSnd], by decide⟩

/-- **The disabled-root test, live**: the command's checker finds the right component's tree. -/
theorem t7_disabled : libXVChecker.check tblSnd .nil ff (.pair .bot .bot) = some (.inl (.pairSnd .fail)) := by
  decide +kernel

/-- **The counterexample to filtering a global first success**: the global search's first success
is the left component's, so filtering it by the table gives nothing. -/
theorem t7_filter : (absCert? (Γ := []) .nil ff).filter (·.root ∈ [Root.pairSnd]) = none := rfl

end T7

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.R3Tests.t1_at4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t1_at4
/-- info: 'Cleap.Bridge.R3Tests.t3' does not depend on any axioms -/
#guard_msgs in #print axioms t3
/-- info: 'Cleap.Bridge.R3Tests.t6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6
/-- info: 'Cleap.Bridge.M1Client.exists_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_iff

end Cleap.Bridge.R3Tests
