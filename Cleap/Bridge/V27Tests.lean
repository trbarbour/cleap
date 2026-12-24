import Cleap.Bridge.V24Checker
import Cleap.Bridge.V23Tests

/-!
# Cleap.Bridge.V27Tests: what a step runs, on small terms and on the units with the exception (step V27)

doc/TASK-V27.md T2 to T5, H6, H7. Test module. T1, the two mutants that the validator didn't catch, is in
`Cleap.Bridge.V26Tests` (T3 there), and the verdicts on the units of the tree are in
`Cleap.Bridge.V24Exception`, whose pins stand as they were.
-/

namespace Cleap.Bridge.V27Tests

open Lean Meta Elab
open KicsLean (ID NonDet)
open Cleap.Bridge.V23Term
open Cleap.Bridge.V27Runs
open Cleap.Bridge.V23Rec (filterTerm)
open Cleap.Meta.PairGen (CheckedUnit checkedUnit G3Checker G3Reading g3Exception sitesOf)

/-- A reading of the calls that shows which were read: the predicate at any site answers `d`. -/
def alg (d : _root_.Bool.L) : Alg _root_.Bool.L (List Nat) where
  call n := [n]
  ask _ := d
  sel v x y := match v with
    | .false => x
    | .true => y
    | _ => x ++ y
  f0 _ := []
  f1 _ x := 7 :: x
  f2 _ x y := x ++ y

/-- The events of a term where the predicate answers `d`, on path `ω`: site and tick. -/
def events (e : Tm [] [] .list) (d : _root_.Bool.L := .true) (ω : Path := fun _ => 0) : List (Nat × Nat) :=
  (e.exec (alg d) (armsAt ω 1)).2.map fun ev => (ev.site, ev.tick)

/-! ## T2: a matcher that runs an arm twice -/

/-- The arms that the class's matcher runs, each twice. -/
def twice (v : _root_.Bool.L) : List Bool := (armsAt (fun _ => 0) 1 v).flatMap fun b => [b, b]

example : (filterTerm.exec (alg .false) (armsAt (fun _ => 0) 1)).2.map (·.site) = [0, 1] := by decide
example : (filterTerm.exec (alg .false) twice).2.map (·.site) = [0, 1, 1] := by decide

-- the value is the same, for every term and reading: no equation between values tells the two apart
example (A : Alg _root_.Bool.L (List Nat)) (e : Tm [] [] .list) :
    (e.exec A (armsAt (fun _ => 0) 1)).1 = (e.exec A twice).1 :=
  (exec_value _ e).trans (exec_value _ e).symm

/-! ## T3: a site that is dead on one path and live on another -/

/-- An identity. -/
def i₀ : ID := default

/-- The predicate's answer: either, by one choice. -/
def either : _root_.Bool.L := .choice i₀ [0, 0] fun | 0 => .false | _ => .true

example : events filterTerm either (fun _ => 0) = [(0, 0), (1, 1)] := by decide
example : events filterTerm either (fun _ => 1) = [(0, 0), (2, 1)] := by decide
-- no arm is selected: neither call runs
example : events filterTerm .fail = [(0, 0)] := by decide
-- a hole is a choice too, and its third alternative is none
example : events filterTerm (.hole i₀) (fun _ => 1) = [(0, 0), (2, 1)] := by decide
example : events filterTerm (.hole i₀) (fun _ => 2) = [(0, 0)] := by decide

/-! ## T4: read twice, written twice, delayed -/

-- one call, bound and read twice: it runs once
example : events (.bind (.call 1) (.op2 0 (.read .here) (.read .here))) = [(1, 0)] := by decide
-- two calls: two events, also where the two are written the same (S1 refuses that term)
example : events (.op2 0 (.call 1) (.call 2)) = [(1, 0), (2, 1)] := by decide
example : events (.op2 0 (.call 1) (.call 1)) = [(1, 0), (1, 1)] := by decide
example : (Tm.op2 0 (.call 1) (.call 1) : Tm [] [] .list).once = false := by decide
-- delayed: once for each run, and not at all without one
example : events (.delay (.call 1) (.op2 0 (.run .here) (.run .here))) = [(1, 0), (1, 1)] := by decide
example : events (.delay (.call 1) (.op0 0)) = [] := by decide
example : events (.bind (.call 1) (.op0 0)) = [(1, 0)] := by decide

/-! ## The lemma on a unit of the tree -/

-- On no path does a step of `List.filter` run a site twice, whatever the predicate.
example {α : Type} [NonDet α] (ω : Path) (p n s) (h : α) (t) :
    ((stepAt List.filter.L List.filter.M1.L List.filter.occOps List.filter.occTerm ω p n s h t).2.map
      (·.site)).Nodup :=
  (V27Runs.oblSays.runs List.filter.occObl).once ω p n s h t

/-! ## A table that hides a call

`V23Tests.sameSite` makes two calls at one site, each an argument of an operation: what G3 is there to refuse. A
trusted function might say that its step is one call, in an operation that takes its result twice. No equation
tells the two apart, and written out the one is the other. The writer refuses such an operation. -/

/-- A checker that says so of `sameSite`, with this operation, and with honest sites. Its statement mentions the
data and is true: what a statement has to say isn't tested here. -/
def concealing (op : Expr → MetaM Expr) (e : Tm [] [] .list) : MetaM G3Checker := do
  let u : V24Decide.Subject := ⟨`Cleap.Bridge.V23Tests.sameSite, ``List.filter, ``List.filter.M1.L⟩
  let term := V23Arm.quoteTm e
  let table ← forallBoundedTelescope (← getConstInfo u.G).type (some 7) fun xs _ => do
    let α := xs[0]!
    withLocalDeclD `h α fun h => do
      let F : V23Arm.Frame := ⟨u.G, u.matcher, α, xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, h, h⟩
      let two := V23Arm.OpTab.mk #[] #[← op α] #[← etaExpand (mkApp (mkConst ``V21Twin.glue) α)]
      mkLambdaFVars #[α, xs[1]!, h] (F.quoteOps two)
  let refl (e : Expr) : MetaM Expr := mkEqRefl e
  let pf ← mkAppM ``And.intro #[← refl term, ← mkAppM ``And.intro #[← refl table,
    ← mkAppM ``And.intro #[← refl (mkConst u.G), ← refl (mkConst (u.unit ++ `L))]]]
  let thm := `Cleap.Bridge.V27Tests.hidden
  let ty ← inferType pf
  addDecl (.thmDecl { name := thm, levelParams := [], type := ty, value := pf })
  Cleap.Meta.recordGeneratedProofs #[thm]
  return {
    obligation := fun G => return { term, table, sites := ← sitesOf G, statement := ty }
    write := fun _ => V31Write.write u
    propose := fun _ => return thm }

/-- `fun r => glue r r`, or `fun r => r`. -/
def onResult (twice : Bool) (α : Expr) : MetaM Expr := do
  withLocalDeclD `r (← mkAppM ``_root_.List.L #[α]) fun r => do
    mkLambdaFVars #[r] (← if twice then mkAppM ``V21Twin.glue #[r, r] else pure r)

-- the hidden call; then the honest term, which the arm is: S1 is what refuses that one, and this checker doesn't
-- ask for it
/--
info: withheld: the table handed over has an operation that doesn't use each of its results once
---
info: proved
-/
#guard_msgs in
#eval show MetaM Unit from do
  for (op, e) in [(onResult true, (.op1 0 (.call 1) : Tm [] [] .list)),
      (onResult false, .op2 0 (.call 1) (.call 1))] do
    withoutModifyingEnv do
      let c ← concealing op e
      match ← g3Exception (return some c) `Cleap.Bridge.V23Tests.sameSite.G with
      | .proved _ => logInfo "proved"
      | .withheld why => logInfo m!"withheld: {why}"
      | .none => logInfo "none"

/-! ## H7: a class comes with its lemma -/

/-- error: Fields missing: `says` -/
#guard_msgs in
example : V24Checker.UnitClass where
  name := "a class without its lemma"
  misfit? := V24Decide.misfit?
  stated := V24Checker.filterClass.stated
  target := V24Checker.filterClass.target
  write := V24Checker.filterClass.write

/-- error: Fields missing: `runs` -/
#guard_msgs in
example : V27Runs.Says where
  obl := V23Rec.Obl

/-- An obligation that leaves out what is said of runs. -/
def Less {α : Type} [NonDet α]
    (L : Nat → KicsLean.Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (G : (KicsLean.Supply → V20Filter.Pred α → _root_.List.L α → _root_.List.L α) → Nat → KicsLean.Supply →
      V20Filter.Pred α → _root_.List.L α → _root_.List.L α)
    (_M : Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α)
    (_o : α → V21Occ.Ops (_root_.List.L α)) (_e : Tm [] [] .list) : Prop := V20Filter.IsFilterL L G

/-- `List.filter`'s class, stating `Less` where it states `Obl`. -/
def lessClass : V24Checker.UnitClass := { V24Checker.filterClass with
  name := "a class with another's lemma"
  stated := fun u => return (← V24Checker.filterClass.stated u).replace fun
    | .const ``V23Rec.Obl _ => some (mkConst ``Less)
    | _ => none }

-- the lemma of another obligation; a constant that is no lemma; the class as it is
/--
info: a class with another's lemma: what it states is not the obligation of `Cleap.Bridge.V27Runs.oblSays`, so no lemma says what it means for the runs
---
info: a recursion on a list with a predicate: `Cleap.Bridge.V23Rec.filterTerm` is not an obligation with its lemma
---
info: accepted
-/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let some u ← V24Decide.subject? ``List.filter | throwError "not lifted"
  for c in [lessClass, { V24Checker.filterClass with says := ``filterTerm }, V24Checker.filterClass] do
    try discard <| V24Checker.dispatch [c] u (·.obligation u); logInfo "accepted"
    catch e => logInfo e.toMessageData

/-! ## H6, T5: the checked term, read back -/

/--
info: List.filter: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))); its quotation is the checked one: true
---
info: Cleap.Bridge.V23Lams.reject: bind (ask 0) (select (read 0) (op1 0 (call 1)) (call 2)); its quotation is the checked one: true
---
info: Cleap.Bridge.V23Lams.inside: op1 0 (bind (ask 0) (select (read 0) (op0 0) (call 1))); its quotation is the checked one: true
---
info: Cleap.Bridge.V23Lams.redex: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))); its quotation is the checked one: true
-/
#guard_msgs in
#eval show MetaM Unit from do
  for u in [`List.filter] ++ [`reject, `inside, `redex].map (`Cleap.Bridge.V23Lams ++ ·) do
    let .proved c ← checkedUnit (u ++ `G) | throwError "no exception"
    let e ← ofExcept (V27Write.checkedTm c)
    logInfo m!"{u}: {V23Arm.text e}; its quotation is the checked one: {V23Arm.quoteTm e == c.term}"

-- Terms of every form come back; an expression that isn't a quotation doesn't.
/-- info: (true, true) -/
#guard_msgs in
#eval show MetaM (Bool × Bool) from do
  let es : List (Tm [] [] .list) := [filterTerm,
    .delay (.ask 3) (.bind (.call 0) (.delay (.read .here)
      (.select (.run (.there .here)) (.op2 1 (.run .here) (.read .here)) (.op1 2 (.op0 4)))))]
  let e := V23Arm.quoteTm filterTerm
  return (es.all fun e => V27Write.unquoteTm (V23Arm.quoteTm e) == some e,
    [mkNatLit 0, mkConst ``filterTerm, .mdata {} e, e.appFn!].all fun e => (V27Write.unquoteTm e).isNone)

end Cleap.Bridge.V27Tests
