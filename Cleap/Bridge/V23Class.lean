import Cleap.Bridge.V24Decide

/-!
# Cleap.Bridge.V23Class: the evidence for one unit, and the comparison (steps V23.2 to V23.4): the commands

doc/TASK-V23.md W1, W6 to W9, and the conditions of `doc/NOTE-G3-LIFTER.md` section 6.

`Cleap.Bridge.V24Decide.decideUnit` decides, and these commands call it.

**`#logic_occurrences u`** emits, recorded and rolled back together on a failure:

* `u.occTerm`, `u.occOps`: the term and its operations;
* `u.occUnit`: the unit's equations. S4 is the one on `cons`, and the kernel checks it by `rfl`;
* `u.occObl`: the obligation of refusal G3 on that term (`V23Rec.Obl`).

**A disagreement withholds the exception, and nothing else** (W8): the command says so, shows both
terms, emits nothing and succeeds. A unit outside the class, a failed S4 and a declaration that Lean
rejects are errors.

**`#occurrence_compare u`** runs every check on the unit and prints each result, whether or not the
exception holds. The exception answers refusal G3 alone. Production's verdict stands in any case.
-/

namespace Cleap.Bridge.V23Class

open Lean Meta Elab Command Term
open Cleap.Bridge.V24Evidence (elabClosed addGenData)
open Cleap.Bridge.V24Decide
open Cleap.Bridge.V23Term
open Cleap.Bridge.V23Arm

/-! ## The evidence -/

def termType : Expr := mkApp3 (mkConst ``Tm) (quoteCx []) (quoteCx []) (quoteTy .list)

/-- The declarations of the evidence. An error here fails the generation (W8). -/
def prove (u : Subject) (f : Found) : TermElabM Unit := do
  let i (n : Name) := mkIdent (u.unit ++ n)
  addGenData (u.unit ++ `occTerm) termType (quoteTm f.term)
  let opsTy ← elabClosed (← `(term| ((∀ {α : Type} [KicsLean.NonDet α], α →
    Cleap.Bridge.V21Occ.Ops (_root_.List.L α)) : Type 1))) (mkSort 2)
  addGenData (u.unit ++ `occOps) opsTy f.ops
  let (L, G, M) := (i `L, i `G, mkIdent u.matcher)
  let .str m _ := u.matcher | throwError "`{u.matcher}` is not a lifted matcher"
  let MG := mkIdent (m ++ `G)
  let ty ← elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
    Cleap.Bridge.V20Filter.IsFilterL (@$L α inst) (@$G α inst) ∧
    Cleap.Bridge.V23Rec.IsUnitG (@$G α inst) (@$M α inst) (@$(i `occOps) α inst) $(i `occTerm) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolL (@$M α inst) (@$MG α inst) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolG (@$MG α inst)) : Prop))) (mkSort 0)
  let val ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
    ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩)) ty
  Cleap.Meta.PairGen.addGenTheorem (u.unit ++ `occUnit) ty val
  let ty ← oblType u
  let c := i `occUnit
  let val ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
    Cleap.Bridge.V23Rec.obl_of (@$c α inst).1 (@$c α inst).2.1 (@$c α inst).2.2.1 (@$c α inst).2.2.2
      (by decide))) ty
  Cleap.Meta.PairGen.addGenTheorem (u.unit ++ `occObl) ty val

/-- **`#logic_occurrences u`**: see the module's documentation. -/
def occurrences (u : Name) : TermElabM Unit := do
  let some u ← subject? u | throwError "#logic_occurrences: `{u}` is not a lifted unit"
  match ← decideUnit u with
  | .error w@(.notClass _) => throwError "#logic_occurrences: `{u.unit}` is {w.message}"
  | .error w => logInfo m!"#logic_occurrences {u.unit}: no evidence is made. {w.message}"
  | .ok f =>
    prove u f
    logInfo m!"#logic_occurrences {u.unit}: {text f.term}, with {f.term.runs.length} runs; \
      the arm written from it is production's, and reads back as it; {u.unit ++ `occObl} (the \
      obligation of G3), from {u.unit ++ `occTerm}, {u.unit ++ `occOps} and {u.unit ++ `occUnit}"

/-- `#logic_occurrences u` (step V23). -/
syntax (name := logicOccurrences) "#logic_occurrences " ident : command

/-- The entry point of `#logic_occurrences`, under the shared rollback wrapper. -/
@[command_elab logicOccurrences] def elabLogicOccurrences : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| occurrences u

/-! ## The comparison -/

/-- The checks a level goes through, each apart. Production makes the first two in one pass, and stops
at the first refusal. -/
inductive Check where
  /-- Refusal G3: a recursive call where one written call may stand for several, or two at one supply. -/
  | g3
  /-- Every recursive call has a literal site. -/
  | digits
  /-- The validator, against the lifter's record. -/
  | validator
  deriving DecidableEq, Repr

def Check.text : Check → String
  | .g3 => "G3"
  | .digits => "literal sites"
  | .validator => "the validator"

/-- The supplies of the recursive calls in a body. The supply's place among the arguments is read from the
level's type: production's `recCallSupplies` takes the third, which is a number recursion's. -/
def callSupplies (G : Name) (i : Nat) (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app f a =>
      let acc := go a (go f acc)
      if e.getAppFn.isConstOf G && e.getAppNumArgs == i + 1 then acc.push a else acc
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- **Every check on level `G`**, with its refusal. None is skipped because another refuses. -/
def findings (G : Name) : MetaM (List (Check × Option String)) := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) |
    return [(.digits, some "it has no unfolding equation")]
  let (g3, digits) ← forallTelescopeReducing (← inferType (mkConst eqDef)) fun _ b => do
    let some (_, _, r) := b.eq? | return (none, some "its unfolding equation is no equation")
    let r := Cleap.Meta.PairGen.zetaSupplies r
    let arity := (← getConstInfo G).type.getForallBinderNames.length
    let fault ← (← Cleap.Meta.PairGen.recCallFault G arity r).mapM (·.toString)
    let some i ← forallTelescope (← getConstInfo G).type fun xs _ => do
        return (← xs.mapM inferType).findIdx? (·.isConstOf ``KicsLean.Supply) |
      return (fault, none) -- no supply, and no site
    let mut seen : Array (Nat × Expr) := #[]
    let mut sharedAt := none
    let mut loose := none
    for e in callSupplies G i r do
      unless e.isAppOfArity ``Cleap.Supply.site 2 do continue
      let (j, base) := (e.appFn!.appArg!, e.appArg!)
      let d? ← if j.hasLooseBVars || base.hasLooseBVars then pure none
        else pure (← whnf j).rawNatLit?
      match d? with
      | none => loose := some "a recursive call at a supply that isn't a literal site"
      | some d =>
        if seen.contains (d, base) then sharedAt := some s!"two recursive calls at site {d}"
        seen := seen.push (d, base)
    return (fault <|> sharedAt, loose)
  let v ← match ← Cleap.Meta.PairGen.validateDecl G with
    | .accept => pure none
    | .refuse why => pure (some why)
    | .noRecord c => pure (some s!"no record ({c.text})")
  return [(.g3, g3), (.digits, digits), (.validator, v)]

/-- **The outcome**: the first refusal that stands. A granted exception answers G3, and no other. -/
def outcome (granted : Bool) (fs : List (Check × Option String)) : Option (Check × String) :=
  fs.findSome? fun (c, r) => if granted && c = .g3 then none else r.map (c, ·)

/-- The comparison on a unit, given whether the exception holds. -/
def report (G : Name) (no : Option MessageData) : MetaM MessageData := do
  let fs ← findings G
  let line := fs.map fun (c, r) => m!"{c.text} {if r.isNone then "accepts" else "refuses"}"
  let exc := match no with
    | none => m!"the exception to G3 holds"
    | some why => m!"no exception to G3: {why}"
  let out := match outcome no.isNone fs with
    | none => m!"nothing else refuses it"
    | some (c, _) => m!"it would be refused still, by {c.text}"
  return m!"{G}: {MessageData.joinSep line ", "}; {exc}; {out}; production's verdict stands"

/-- `#occurrence_compare u`: every check on the unit, and the exception. Emits nothing. -/
elab "#occurrence_compare " u:ident : command => liftTermElabM do
  let some u ← subject? u.getId | throwError "#occurrence_compare: `{u.getId}` is not a lifted unit"
  logInfo (← report u.G (← noException? u (u.unit ++ `occObl)))

end Cleap.Bridge.V23Class
