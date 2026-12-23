import Cleap.Bridge.S5Guard

/-!
# Cleap.Bridge.PairGenPins: the hand pairing before step V4 (C1)

doc/TASK-V4.md V4.0, test C1. The completeness and soundness proofs of the pairing for `call5`,
`call6`, `call6U` and `predQ` are written by hand today: each chooses its rules and their
arguments. This file counts, for each hand proof, the applications of pairing rules (`Cmp.*`,
`CmpF.*`, `Snd.*`, `Supp.*`, `LetCmp.*`) that occur in its proof term, and lists the other
declarations of the bridge it calls (hand helpers such as `addV_cmpF`). After V4.3 no route
theorem uses any of them (`PairGenTests.lean`).
-/

namespace Cleap.Bridge.PairGenPins

open Lean Meta

/-- A pairing rule: a declaration of the bridge whose last-but-one component names a rule family. -/
def isRule (n : Name) : Bool :=
  (`Cleap.Bridge).isPrefixOf n &&
    match n with
    | .str (.str _ fam) _ => fam == "Cmp" || fam == "CmpF" || fam == "Snd" || fam == "Supp" ||
        fam == "LetCmp"
    | _ => false

/-- The pairing rules a declaration's proof term applies, with counts, and the other bridge
declarations it calls. -/
def ruleUses (d : Name) : MetaM (List (Name × Nat) × List Name) := do
  let some ci := (← getEnv).find? d | throwError "unknown {d}"
  let some v := Cleap.Meta.valueOrProof? ci | throwError "{d} has no value"
  let mut rules : Std.HashMap Name Nat := {}
  let mut helpers : Std.HashSet Name := {}
  let rec go (e : Expr) (m : Std.HashMap Name Nat) (h : Std.HashSet Name) :
      Std.HashMap Name Nat × Std.HashSet Name :=
    match e with
    | .const c _ =>
      if isRule c then (m.insert c (m.getD c 0 + 1), h)
      else if (`Cleap.Bridge).isPrefixOf c && !c.isInternal then (m, h.insert c) else (m, h)
    | .app f a => let (m, h) := go f m h; go a m h
    | .lam _ t b _ | .forallE _ t b _ => let (m, h) := go t m h; go b m h
    | .letE _ t v b _ => let (m, h) := go t m h; let (m, h) := go v m h; go b m h
    | .mdata _ b | .proj _ _ b => go b m h
    | _ => (m, h)
  (rules, helpers) := go v rules helpers
  let rs := rules.toList.map (fun (n, k) => (n.replacePrefix `Cleap.Bridge .anonymous, k))
  let env ← getEnv
  let hs := (helpers.toList.filter fun c =>
      match env.find? c with
      | some (.thmInfo _) => true
      | _ => false).map (·.replacePrefix `Cleap.Bridge .anonymous)
  return (rs.mergeSort (fun a b => a.1.toString ≤ b.1.toString),
    hs.mergeSort (fun a b => a.toString ≤ b.toString))

def report (ds : List Name) : MetaM Unit := do
  for d in ds do
    let (rs, hs) ← ruleUses d
    let total := rs.foldl (fun s r => s + r.2) 0
    let rsS := ", ".intercalate (rs.map fun (n, k) => s!"{n} ×{k}")
    let hsS := ", ".intercalate (hs.map toString)
    logInfo m!"{d.replacePrefix `Cleap.Bridge .anonymous}: {total} rule applications: {rsS}; hand lemmas called: {hsS}"

/-- info: LetFuelCall.call5_cmpF: 5 rule applications: PairChecked.CmpF.let_ ×1, PairComplete.Cmp.free ×1, PairComplete.Supp.hole ×1, PairLetF.CmpF.letF ×1, PairRecGen.Supp.addR ×1; hand lemmas called: LetFuelCall.addV_cmpF, LetFuelCall.call5_toRef, LetFuelCall.letCmp_add₂, PairLetF.addR_refines -/
#guard_msgs in
run_meta report [`Cleap.Bridge.LetFuelCall.call5_cmpF]

/-- info: LetFuelCall.call5_snd: 3 rule applications: PairSound.Snd.free ×1, PairSound.Snd.let_ ×2; hand lemmas called: LetFuelCall.addV_snd, LetFuelCall.call5_toRef -/
#guard_msgs in
run_meta report [`Cleap.Bridge.LetFuelCall.call5_snd]

/-- info: S5Guard.body_cmpF: 2 rule applications: PairLetF.CmpF.letF ×1, PairRecGen.Supp.addR ×1; hand lemmas called: LetFuelCall.addV_cmpF, LetFuelCall.letCmp_add₂, PairLetF.addR_refines -/
#guard_msgs in
run_meta report [`Cleap.Bridge.S5Guard.body_cmpF]

/-- info: S5Guard.call6_cmpF: 7 rule applications: PairChecked.CmpF.let_ ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.nzero ×1, PairComplete.Supp.hole ×1, PairCompleteF.Cmp.toF ×1, PairRoute.CmpF.atom ×1, PairRoute.CmpF.choice ×1; hand lemmas called: S5Guard.body_cmpF, S5Guard.call6_toRef -/
#guard_msgs in
run_meta report [`Cleap.Bridge.S5Guard.call6_cmpF]

/-- info: S5Guard.call6U_cmpF: 7 rule applications: PairChecked.CmpF.let_ ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.nzero ×1, PairComplete.Supp.hole ×1, PairCompleteF.Cmp.toF ×1, PairRoute.CmpF.atom ×1, PairRoute.CmpF.choice ×1; hand lemmas called: S5Guard.body_cmpF, S5Guard.call6U_toRef -/
#guard_msgs in
run_meta report [`Cleap.Bridge.S5Guard.call6U_cmpF]

/-- info: S5Guard.predQ_cmp: 10 rule applications: PairComplete.Cmp.atom ×1, PairComplete.Cmp.case ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.let_ ×1, PairComplete.Cmp.nzero ×1, PairComplete.Cmp.var ×2, PairComplete.Supp.hole ×2, PairRoute.Cmp.letVar ×1; hand lemmas called: AtomPairedGen.IsCaseL.toRef, S5Guard.predQ_case, S5Guard.predQ_caseL -/
#guard_msgs in
run_meta report [`Cleap.Bridge.S5Guard.predQ_cmp]

end Cleap.Bridge.PairGenPins
