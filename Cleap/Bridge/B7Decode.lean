import Cleap.Bridge.B7Names

/-!
# Cleap.Bridge.B7Decode: statements read by binder name (step B7, B7.5)

doc/TASK-B7.md Y6, O4–O6. The registry reads every registered claim statement through one checked
decoder per family (`Cleap.Meta.decodeStatement`, interface `Cleap.Meta.claimFamilies`, version
`Cleap.Meta.statementInterfaceVersion`), by the binder names of the family's head. The fixtures
below are copies of `Cleap.Bridge.Covered` with one change each; each is read as `Covered`'s roles
would be, through a family of the same roles with the fixture's head.

* **O4** an implicit argument inserted before the roles: decoded, the same roles as the real
  statement's, and rebuilt from them to a statement definitionally equal to the decoded one.
* **O5** the role `view` renamed `obs`: refused, naming `view`.
* **O6** the expected binder names under another head: refused, by the decoder and by registration.
-/

open Lean Meta Elab Command Cleap.Meta KicsLean
open Cleap.Source (Ty Tm Val)
open Cleap.Tests (N)

namespace Cleap.Bridge.B7Decode

section Fixtures

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β]
  [BranchTerm α β]

/-- `Covered` with an instance argument inserted before the roles. -/
def CoveredInst [Nonempty β] {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  Cleap.Bridge.Covered S sch e view P

/-- `Covered` with a plain implicit argument inserted before the roles. -/
def CoveredImpl {extra : Nat} {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  extra = extra ∧ Cleap.Bridge.Covered S sch e view P

/-- `Covered` with the role `view` renamed `obs`. -/
def CoveredRenamed {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (obs : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  Cleap.Bridge.Covered S sch e obs P

/-- The binder names of `Covered`, under another head. -/
def NotCovered {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  Cleap.Bridge.Covered S sch e view P

end Fixtures

/-- The family of `Covered`'s roles under the head `h`. -/
def asCovered (h : Name) : StatementFamily := { claimFamily `Cleap.Bridge.Covered with head := h }

/-- The real statement: coverage of `b7q` at `Cleap.Bridge.B7FastA.fast`, as registered. -/
def realStatement : MetaM Expr :=
  thmType `Cleap.Bridge.B7Base.b7q.covered_at.Cleap.Bridge.B7FastA.fast

/-- Whether two decodings have definitionally equal roles. -/
def sameRoles (fam : StatementFamily) (r₁ r₂ : Roles) : MetaM Bool :=
  fam.roles.allM fun r => isDefEq (r₁.get! r.name) (r₂.get! r.name)

/-! ## O4: an inserted implicit argument is harmless -/

/-- info: instance inserted: same roles true, rebuilt true; implicit inserted: same roles true -/
#guard_msgs in
run_meta do
  let real ← realStatement
  let r ← decodeStatement (claimFamily `Cleap.Bridge.Covered) real
  -- The statement of the fixture with an instance argument, from the real roles.
  let famI := asCovered ``CoveredInst
  let stI ← rebuildStatement famI
    [(`S, r.get! `S), (`sch, r.get! `sch), (`e, r.get! `e), (`view, r.get! `view), (`P, r.get! `P)]
  let rI ← decodeStatement famI stI
  let sameI ← sameRoles famI r rI
  -- Rebuilt from its own roles, it is the statement decoded.
  let back ← rebuildStatement famI
    [(`S, rI.get! `S), (`sch, rI.get! `sch), (`e, rI.get! `e), (`view, rI.get! `view), (`P, rI.get! `P)]
  let rebuilt ← isDefEq back stI
  -- A plain implicit argument: the statement is written with it; the roles are found by name.
  let famP := asCovered ``CoveredImpl
  let stP ← mkAppOptM ``CoveredImpl #[none, none, none, none, none, none, none, none,
    some (mkNatLit 3), some (r.get! `a), some (r.get! `S), some (r.get! `sch), some (r.get! `e),
    some (r.get! `view), some (r.get! `P)]
  let rP ← decodeStatement famP stP
  let sameP ← sameRoles famP r rP
  logInfo m!"instance inserted: same roles {sameI}, rebuilt {rebuilt}; implicit inserted: same roles {sameP}"

/-! ## O5: a renamed role is refused, naming it -/

/--
info: refused: logic: `Cleap.Bridge.B7Decode.CoveredRenamed` has no binder named `view`, a role of the statement interface (version 1, roles β, a, S, sch, e, view, P): the role was renamed or removed, so the statement is not read (Y6 of doc/TASK-B7.md)
-/
#guard_msgs in
run_meta do
  let r ← decodeStatement (claimFamily `Cleap.Bridge.Covered) (← realStatement)
  let st ← mkAppM ``CoveredRenamed #[r.get! `S, r.get! `sch, r.get! `e, r.get! `view, r.get! `P]
  try
    discard <| decodeStatement (asCovered ``CoveredRenamed) st
    logInfo "decoded"
  catch e => logInfo m!"refused: {e.toMessageData}"

/-! ## O6: the expected names under another head are refused -/

-- By the decoder of `Covered`'s family.
/--
info: refused: logic: the statement
  NotCovered B7Base.b7q.ctx B7FastA.fast (Tm.free.let_ (Tm.var Source.Var.here).succ.succ) scalarView B7Base.b7q.L
is not of the family `Cleap.Bridge.Covered` (statement interface version 1); a statement is read only by its head, never by its binder names alone (Y6 of doc/TASK-B7.md); and no family of the table has its head: true
-/
#guard_msgs in
run_meta do
  let r ← decodeStatement (claimFamily `Cleap.Bridge.Covered) (← realStatement)
  let st ← mkAppM ``NotCovered #[r.get! `S, r.get! `sch, r.get! `e, r.get! `view, r.get! `P]
  try
    discard <| decodeStatement (claimFamily `Cleap.Bridge.Covered) st
    logInfo "decoded"
  catch e => logInfo m!"refused: {e.toMessageData}; and no family of the table has its head: {(← decodeAny? claimFamilies st).isNone}"

/-- A theorem stated with the other head. -/
theorem b7q_notCovered : NotCovered Cleap.Bridge.B7Base.b7q.ctx Cleap.Bridge.B7FastA.fast
    (source% Cleap.Bridge.B7Base.b7q) Cleap.Bridge.scalarView Cleap.Bridge.B7Base.b7q.L :=
  Cleap.Bridge.B7Base.b7q.covered_at.Cleap.Bridge.B7FastA.fast

-- And by registration: the names authorise nothing.
/--
error: logic: `Cleap.Bridge.B7Decode.b7q_notCovered` does not state coverage of `Cleap.Bridge.B7Base.b7q`: coverage is universal over late stages, for every observation of a specification (`Cleap.Bridge.Covered`), for a named finite list of observations (`Cleap.Bridge.CoveredOn`), or for named positives (`Cleap.Bridge.CoveredNamed`), at a named schedule (N2, N3 of doc/TASK-B3.md; Z4 of doc/TASK-B4.md; Y7 of doc/TASK-B6.md); a finite table of rounds is not coverage
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.B7Base.b7q covered] b7q_notCovered

end Cleap.Bridge.B7Decode
