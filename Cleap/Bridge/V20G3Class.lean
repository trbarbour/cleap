import Cleap.Bridge.V21Read

/-!
# Cleap.Bridge.V20G3Class: `#logic_g3_class`, the class of step V20.2 by generation (W7)

doc/TASK-V20.md W7, T4, acceptance criterion 2, after Fable's ruling on V20.2. `#logic_g3_class u`
puts the unit `u` in the class of `Cleap.Bridge.V20Filter` or refuses, and emits nothing on a
refusal. Membership is the command succeeding, never a name:

1. the validator, run here on `u`'s body (`u.G`) against the lifter's record of `u`, accepts it
   (the same reading as `validateDecl`: the record by key, the lifter's consumers);
2. the record has the class's shape: one use at `[a]` delegated to a parameter and two at `[j₁]`,
   `[j₂]` delegated to the level (`shapeOK`, by `decide` below);
3. its occurrences before inlining are read (`readBody`) and pass the check of the obligation, and
   its other arms, its matcher and its fuel level are the class's as written (`exactly`): the
   equations below fix values, not how often a call is made;
4. the defining equations `IsFilterL u.L u.G`, `IsFilterG u.G u.M1.L a j₁ j₂ C₁ C₂`,
   `IsCaseBoolL u.M1.L u.M1.G`, `IsCaseBoolG u.M1.G` hold, each field by `rfl`, for the contexts
   `C₁`, `C₂` read from the body.

Since step V21 (doc/TASK-V21.md) the contexts are read from the body under its binders
(`Cleap.Bridge.V21Read`; the equation is still checked by `rfl`), and the command also proves what
refusal G3 protects, on the occurrences before inlining. It refuses a unit whose occurrences give
one supply to two calls on one path, although such a unit can satisfy every equation above.

It emits, recorded for the audit: `u.g3Record` and `u.g3Occs` (the record and the validator's
occurrences, as data), `u.g3Body` and `u.g3Ops` (the step's occurrences before inlining, and its
operations); definitions, `recordGenerated`; `u.g3Class` (the four equations), `u.g3Inv` (H3 of
V20 for `u`: `∀ n p x, G3Inv u.L a j₁ j₂ n p x`, by `filter_H3` from the validator's acceptance
`validate u.g3Record u.g3Occs = none` and `shapeOK`, both by `decide`) and `u.g3Obl` (H1 and H2 of
V21: `G3Obl`, by `g3Obl_of` from the erasure, by `rfl`, and the data's two checks, by `decide`);
theorems, `recordGeneratedProofs`.
The digits come from the record; the kernel checks them against the equations (`rfl`) and against
the record (`decide`). The whole command runs under `Cleap.Meta.Atomic.atomically`: a refusal, or an
injected failure, leaves nothing.
-/

namespace Cleap.Bridge.V20G3Class

open Lean Meta Elab Command Term
open Cleap.Bridge.Regions (Record Occ Use UseKind Callee FnRef FnBase validate)
open Cleap.Bridge.V21Occ (Body)
open Cleap.Bridge.V21Read (readBody)
open Cleap.Meta.PairGen (findRecord recordOfRun readBodyFull NoRecordCause)


/-- A refusal of `#logic_g3_class`. -/
def refuseG3 {α : Type} (u : Name) (msg : MessageData) : MetaM α :=
  throwError m!"#logic_g3_class: `{u}` is not in the class of step V20.2: {msg}"

/-- The record and the occurrences of `u`'s body as the validator reads them, if it accepts. -/
def acceptedReading (u : Name) : MetaM (Record × List Occ) := do
  let G := u ++ `G
  unless (← getEnv).contains G do refuseG3 u m!"it has no level `{G}`"
  let (k, rec) ← match ← findRecord G with
    | .ok kr => pure kr
    | .error v => refuseG3 u m!"no record by key ({repr v})"
  let r ← match recordOfRun k.unit rec with
    | .ok r => pure r
    | .error c => refuseG3 u m!"no record ({c.text})"
  let (os, _, nr) ← try readBodyFull G rec.consumers
    catch e => refuseG3 u m!"the validator cannot read its body: {e.toMessageData}"
  if let some c := nr then refuseG3 u m!"no record ({c.text})"
  let os := Cleap.Meta.PairGen.renumberLams r os
  if let some why := validate r os then refuseG3 u m!"the validator refuses it: {why}"
  return (r, os)

/-- The class's digits from a record: the parameter's use `[a]` and the level's two `[j₁]`, `[j₂]`,
in the record's order. -/
def digitsOf (u : Name) (r : Record) : MetaM (Nat × Nat × Nat) := do
  unless r.lams.isEmpty do refuseG3 u m!"its record has lifted lambdas"
  let one : Use → Option Nat := fun x => match x.path with | [d] => some d | _ => none
  let params := r.unit.filterMap fun x => match x.kind with
    | .delegate (.param _) => one x | _ => none
  let selfs := r.unit.filterMap fun x => if x.kind == .delegate .self then one x else none
  match params, selfs, r.unit.length with
  | [a], [j₁, j₂], 3 => return (a, j₁, j₂)
  | _, _, _ => refuseG3 u m!"its record is not one use delegated to a parameter and two to the \
      level, each at a one-digit path"

/-- Elaborates a closed term against a type, failing on any error. -/
def elabClosed (stx : TSyntax `term) (ty : Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| Term.elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSyntheticSorry then throwError "not fully elaborated"
  return e

/-- A value as a closed term of type `ty`, through its `Repr` (which prints full constructor names):
parsed and elaborated. Nothing rests on the round trip: H3 is stated about the reflected data, and
the kernel decides the validator's acceptance and the shape on it. No `ToExpr` instance is declared,
since one would change how every importing module's `#eval` prints these types. -/
def reflectRepr {α : Type} [Repr α] (x : α) (ty : Expr) : TermElabM Expr := do
  let txt := toString (repr x)
  let stx ← match Parser.runParserCategory (← getEnv) `term txt with
    | .ok stx => pure stx
    | .error e => throwError "internal: the record's text does not parse: {e}"
  elabClosed ⟨stx⟩ ty

/-- Adds a generated definition of data and records it for the audit. -/
def addGenData (n : Name) (ty val : Expr) : MetaM Unit := do
  addDecl (.defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe []))
  if ← Cleap.Meta.Atomic.recordable n then Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.Atomic.checkpoint "decl"

/-- The type of V20's invariant for unit `u` at its digits. -/
def invType (u : Name) (a j₁ j₂ : Nat) : TermElabM Expr := do
  let q (d : Nat) := Syntax.mkNumLit (toString d)
  elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α] (n : Nat)
      (p : Cleap.Bridge.V20Filter.Pred α) (x : _root_.List.L α),
      Cleap.Bridge.V20Filter.G3Inv (@$(mkIdent (u ++ `L)) α inst) $(q a) $(q j₁) $(q j₂) n p x)
      : Prop))) (mkSort 0)

/-- The type of the obligation for unit `u` at its digits, on its data `u.g3Body`, `u.g3Ops`. -/
def oblType (u : Name) (a j₁ j₂ : Nat) : TermElabM Expr := do
  let q (d : Nat) := Syntax.mkNumLit (toString d)
  let i (n : Name) := mkIdent (u ++ n)
  elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
      Cleap.Bridge.V21Occ.G3Obl (@$(i `L) α inst) (@$(i `G) α inst) (@$(i `M1.L) α inst)
        (@$(i `g3Ops) α inst) $(i `g3Body) $(q a) $(q j₁) $(q j₂)) : Prop))) (mkSort 0)

/-- **`#logic_g3_class u`** (step V20.2): see the module's documentation. -/
def g3Class (u : Name) : TermElabM Unit := do
  let (r, os) ← acceptedReading u
  let (a, j₁, j₂) ← digitsOf u r
  unless Cleap.Bridge.V20Filter.shapeOK r a j₁ j₂ do
    refuseG3 u m!"its record does not have the class's shape (`shapeOK`)"
  let rd ← readBody (u ++ `G)
  unless rd.matcher == u ++ `M1 ++ `L do
    refuseG3 u m!"its step applies the matcher `{rd.matcher}`, not its own"
  if let some why ← Cleap.Bridge.V21Read.fuelFault u then
    refuseG3 u m!"its fuel level may make another call than its one: {why}"
  unless rd.body.linear do
    refuseG3 u m!"its occurrences before inlining give one supply to two calls on one path: \
      {repr rd.body}"
  unless rd.body.tiedAt a j₁ j₂ [] do
    refuseG3 u m!"its occurrences before inlining do not make the record's calls: {repr rd.body}"
  let nR := u ++ `g3Record
  let nO := u ++ `g3Occs
  let nB := u ++ `g3Body
  let nS := u ++ `g3Ops
  let tyO := mkApp (mkConst ``List [0]) (mkConst ``Occ)
  addGenData nR (mkConst ``Record) (← reflectRepr r (mkConst ``Record))
  addGenData nO tyO (← reflectRepr os tyO)
  addGenData nB (mkConst ``Body) (← reflectRepr rd.body (mkConst ``Body))
  addGenData nS (← inferType rd.ops) rd.ops
  let uL := mkIdent (u ++ `L)
  let uG := mkIdent (u ++ `G)
  let uM := mkIdent (u ++ `M1 ++ `L)
  let uMG := mkIdent (u ++ `M1 ++ `G)
  let qa := Syntax.mkNumLit (toString a)
  let q₁ := Syntax.mkNumLit (toString j₁)
  let q₂ := Syntax.mkNumLit (toString j₂)
  -- the equations, for the contexts read, each field by `rfl`
  let #[c₁, c₂] := rd.ctxs | refuseG3 u m!"internal: its step has no two continuations"
  -- closed over the element type and its instance: applied explicitly below
  let explicit (e : Expr) : Expr := match e with
    | .lam n t (.lam n' t' b _) _ => .lam n t (.lam n' t' b .default) .default
    | e => e
  let c₁ ← Term.exprToSyntax (explicit c₁)
  let c₂ ← Term.exprToSyntax (explicit c₂)
  let tyStx ← `(∀ {α : Type} [inst : KicsLean.NonDet α],
    Cleap.Bridge.V20Filter.IsFilterL (@$uL α inst) (@$uG α inst) ∧
    Cleap.Bridge.V20Filter.IsFilterG (@$uG α inst) (@$uM α inst) $qa $q₁ $q₂
      ($c₁ α inst) ($c₂ α inst) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolL (@$uM α inst) (@$uMG α inst) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolG (@$uMG α inst))
  let valStx ← `(fun {α : Type} [inst : KicsLean.NonDet α] => ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩)
  let (ty, val) ← try
      let ty ← Core.betaReduce (← elabClosed (← `(term| ($tyStx : Prop))) (mkSort 0))
      pure (ty, ← elabClosed valStx ty)
    catch e => refuseG3 u m!"its equations are not the class's (`IsFilterL`, `IsFilterG`, \
      `IsCaseBoolL`, `IsCaseBoolG` by `rfl`, digits {a}, {j₁}, {j₂}): {e.toMessageData}"
  let nC := u ++ `g3Class
  Cleap.Meta.PairGen.addGenTheorem nC ty val
  let cls := mkIdent nC
  let rI := mkIdent nR
  let oI := mkIdent nO
  let invTy ← invType u a j₁ j₂
  let invVal ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
      Cleap.Bridge.V20Filter.filter_H3 (@$cls α inst).1 (@$cls α inst).2.1 (@$cls α inst).2.2.1
        (@$cls α inst).2.2.2 (r := $rI) (occs := $oI) (by decide) (by decide))) invTy
  Cleap.Meta.PairGen.addGenTheorem (u ++ `g3Inv) invTy invVal
  let oblVal ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
      Cleap.Bridge.V21Occ.g3Obl_of (o := @$(mkIdent nS) α inst) (B := $(mkIdent nB))
        (fun _ _ _ _ _ _ => rfl) (@$cls α inst).2.2.1 (@$cls α inst).2.2.2 (by decide) (by decide)
        (@$(mkIdent (u ++ `g3Inv)) α inst))) (← oblType u a j₁ j₂)
  Cleap.Meta.PairGen.addGenTheorem (u ++ `g3Obl) (← oblType u a j₁ j₂) oblVal
  logInfo m!"#logic_g3_class {u}: in the class of step V20.2 (digits {a}, {j₁}, {j₂}); the contexts \
    read their result {rd.uses[0]!} and {rd.uses[1]!} times; {nC}, {u ++ `g3Inv} (V20's invariant), \
    from {nR} and {nO}; {u ++ `g3Obl} (the obligation before inlining), from {nB} and {nS}"

/-- `#logic_g3_class u` (step V20.2). -/
syntax (name := logicG3Class) "#logic_g3_class " ident : command

/-- The entry point of `#logic_g3_class`, under the shared rollback wrapper. -/
@[command_elab logicG3Class] def elabLogicG3Class : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| g3Class u

/-! ## The comparison (steps V20.2 and V21.1) -/

/-- Why production refuses a level, by type (W2). Both `callPosition` and `sharedSupply` are refusal
G3; `other` is anything else (no unfolding equation, a digit that is not a literal). -/
inductive ProdRefusal where
  | callPosition (why : String)
  | sharedSupply (supply : String)
  | other (why : String)
  deriving BEq, Repr

/-- Whether a refusal is G3's. -/
def ProdRefusal.isG3 : ProdRefusal → Bool
  | .callPosition _ | .sharedSupply _ => true
  | .other _ => false

/-- **Production's refusal of level `G`, typed**: the two checks of `productionVerdict`, each asked
for its own answer. `none` when production accepts. -/
def productionRefusal (G : Name) : MetaM (Option ProdRefusal) := do
  match ← Cleap.Meta.PairGen.productionVerdict G with
  | .refuse why =>
    let position ← try
        let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | pure none
        forallTelescopeReducing (← inferType (mkConst eqDef)) fun _ b => do
          let some (_, _, r) := b.eq? | pure none
          let arity := (← getConstInfo G).type.getForallBinderNames.length
          (← Cleap.Meta.PairGen.recCallFault G arity (Cleap.Meta.PairGen.zetaSupplies r)).mapM
            (·.toString)
      catch _ => pure none
    if let some m := position then return some (.callPosition m)
    let shared ← try (← Cleap.Meta.PairGen.sharedRecSupply G).mapM (·.toString)
      catch _ => pure none
    if let some sup := shared then return some (.sharedSupply sup)
    return some (.other why)
  | _ => return none

/-- **Whether theorem `thm` is evidence of type `ty`** (W2): it is a registered generated proof,
and its type is `ty`, not merely its name the expected one. The reason when it is not. -/
def notEvidence? (thm : Name) (ty : Expr) : MetaM (Option String) := do
  let some ci := (← getEnv).find? thm | return some s!"there is no `{thm}`"
  unless ci matches .thmInfo _ do return some s!"`{thm}` is not a theorem"
  unless (Cleap.Meta.generatedProofExt.getState (← getEnv)).contains thm do
    return some s!"`{thm}` is not a registered generated proof"
  unless ci.type == ty do return some s!"`{thm}` has another type than this unit's"
  return none

/-- **Whether `u.g3Body` is the occurrences the reader reads from `u.G` now.** The erasure alone
does not decide it: two units that differ only before inlining have one erasure. -/
def dataIsReading (u : Name) (rd : Cleap.Bridge.V21Read.Reading) : TermElabM Bool := do
  let some (.defnInfo ci) := (← getEnv).find? (u ++ `g3Body) | return false
  return ci.value == (← reflectRepr rd.body (mkConst ``Body))

/-- **The evidence for unit `u`** in theorems `inv` and `obl`: what each lacks, if anything. The
digits are those of the unit's occurrences, read again here. -/
def evidence (u inv obl : Name) : TermElabM (Option String × Option String) := do
  let rd ← try readBody (u ++ `G)
    catch _ => return (some "its occurrences cannot be read", some "its occurrences cannot be read")
  let some (a, j₁, j₂) := rd.body.digits? [] |
    return (some "its occurrences are not the class's", some "its occurrences are not the class's")
  let typed (thm : Name) (ty : TermElabM Expr) : TermElabM (Option String) := do
    let ty ← try ty catch _ => return some s!"there is no statement for `{u}`"
    notEvidence? thm ty
  let i ← typed inv (invType u a j₁ j₂)
  let o ← if rd.body.linear then
      if rd.matcher != u ++ `M1 ++ `L || (← Cleap.Bridge.V21Read.fuelFault u).isSome then
        pure (some "its levels are not the class's as written")
      else if ← dataIsReading u rd then typed obl (oblType u a j₁ j₂)
      else pure (some s!"`{u ++ `g3Body}` is not the occurrences of `{u ++ `G}`")
    else pure (some "its occurrences give one supply to two calls on one path")
  return (i, o)

/-- **The comparison** on level `G` of a unit, given the validator's verdict and the two theorems to
consult. First the raw verdicts. Then, apart, the evidence: V20's invariant, when proved for this
unit; and that the refusal is not needed, only when the obligation of step V21 is proved for this
unit's own occurrences, the validator accepts, and production's refusal is G3. Production's verdict
stands (W10). -/
def compareWith (G : Name) (v : Cleap.Meta.PairGen.Verdict) (inv obl : Name) :
    TermElabM String := do
  let p ← productionRefusal G
  let vt := match v with
    | .accept => "accepts"
    | .refuse _ => "refuses"
    | .noRecord c => s!"has no record ({c.text})"
  let pt := match p with
    | none => "accepts"
    | some r => if r.isG3 then "refuses (G3)" else "refuses (another reason than G3)"
  let raw := s!"{G}: the validator {vt}; production {pt}"
  unless v == .accept && p.isSome do return raw
  let (i, o) ← evidence G.getPrefix inv obl
  let i := if i.isNone then s!"; invariant proved (H3 of step V20: `{inv}`)" else ""
  let o := if o.isNone && (p.any (·.isG3)) then
      s!"; the obligation of G3 proved on its occurrences before inlining (H1 of step V21: \
        `{obl}`), so this refusal isn't needed for this unit" else ""
  return s!"{raw}{i}{o}; production's verdict stands"

/-- The comparison on level `G`, with its record's verdict and its unit's generated theorems. -/
def compareLine (G : Name) : TermElabM String := do
  compareWith G (← Cleap.Meta.PairGen.validateDecl G) (G.getPrefix ++ `g3Inv) (G.getPrefix ++ `g3Obl)

/-- `#record_compare G`: `compareLine` (steps V20.2, V21.1). Emits nothing. -/
elab "#record_compare " g:ident : command => liftTermElabM do
  logInfo (← compareLine g.getId)

end Cleap.Bridge.V20G3Class
