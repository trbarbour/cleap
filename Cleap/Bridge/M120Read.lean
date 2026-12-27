import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M120Read: reading the parts of a reply together or one by one (step M120, a study)

doc/TASK-LEAN-AFTER-976.md, M120; doc/reports/REPORT-M120.md; doc/trace/M120.md. `#logic_neg_show` reads a reply as one record without its last part, the rule left out. **No table and no command uses this module.**

* `value_parts`, `any_parts`: five equations, one for each part, are that one equation. In the fifth, the detail is taken at the status that was already read. `value_whole`, `any_whole`: with step M81's evidence they give the whole displayed reply.
* `Way`: four ways to read the same parts of the same term. `Way.read` gives the literal, which is the same in all.
-/

namespace Cleap.Bridge.M120Read

open Cleap.Source (Ctx Ty Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown (Evidence valueRest anyRest value_exact any_exact)
open Cleap.Bridge.ValRule (libXV)
open KicsLean (Program)
open KicsLean.Graph (CutEvent)

/-! ## Five equations for one -/

section Parts

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}
  {n : Nat} {names : List libXV.Root} {cuts : List CutEvent}

theorem value_parts {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {st : Status libXV.Cert libXV.Root} {d : ValueDetail}
    (hn : rep.j = n) (hs : tbl.names = names) (hc : ans.cuts = cuts) (ht : ans.outcome.status = st) (hd : valueDetail ans.outcome st = d) :
    { valueReply ans with leftOut := none } = (⟨n, names, cuts, st, d, none⟩ : ValueReply) := by
  subst hn hs hc ht hd; rfl

theorem any_parts {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {st : AnyStatus libXV.Cert libXV.Root (Val a)} {d : AnyDetail}
    (hn : rep.j = n) (hs : tbl.names = names) (hc : ans.cuts = cuts) (ht : ans.outcome.status = st) (hd : anyDetail ans.outcome st = d) :
    { anyReply ans with leftOut := none } = (⟨n, names, cuts, st, d, none⟩ : AnyReply a) := by
  subst hn hs hc ht hd; rfl

/-- **The parts and the evidence give the whole displayed reply.** -/
theorem value_whole {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {st : Status libXV.Cert libXV.Root} {d : ValueDetail} {w : Evidence}
    (hn : rep.j = n) (hs : tbl.names = names) (hc : ans.cuts = cuts) (ht : ans.outcome.status = st) (hd : valueDetail ans.outcome st = d) (hr : valueRest tbl q req st w = true) :
    valueReply ans = ⟨n, names, cuts, st, d, none⟩ :=
  value_exact (value_parts hn hs hc ht hd) hr

theorem any_whole {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {st : AnyStatus libXV.Cert libXV.Root (Val a)} {d : AnyDetail} {w : Evidence}
    (hn : rep.j = n) (hs : tbl.names = names) (hc : ans.cuts = cuts) (ht : ans.outcome.status = st) (hd : anyDetail ans.outcome st = d) (hr : anyRest tbl q req st d w = true) :
    anyReply ans = ⟨n, names, cuts, st, d, none⟩ :=
  any_exact (any_parts hn hs hc ht hd) hr

end Parts

/-! ## Ways to read -/

open Lean Meta
open Cleap.Bridge.NegShow (normal coreOf)

/-- To constructors, as the command reduces. -/
def reduced (e : Expr) : MetaM Expr := withTransparency .all (normal NegTableGen.readDepth e)

/-- With `Meta`'s caches as at the start of a command. -/
def fresh {α : Type} (act : MetaM α) : MetaM α := do
  let s ← getThe Meta.State
  modifyThe Meta.State fun s => { s with cache := {} }
  try act finally set s

inductive Way where
  /-- The command's: a record of five projections of the reply, in one reduction. -/
  | together
  /-- Reduce the reply to its constructor once, then its fields. -/
  | record
  /-- The parts one after another, and the detail at the status that was read (`value_parts`). -/
  | carry
  /-- Each projection for itself, with nothing kept from the others. -/
  | apart
  deriving DecidableEq, Repr

def Way.all : List Way := [.together, .record, .carry, .apart]

/-- The parts that are read, by their projections. The last part of a reply isn't among them. -/
def parts : List Name := [``Reply.round, ``Reply.names, ``Reply.cuts, ``Reply.status, ``Reply.detail]

/-- A reply with these parts and no rule left out. -/
def assemble (shown : Expr) (fields : List Expr) : MetaM Expr := do
  let reply ← whnfR (← inferType shown)
  return mkAppN (mkConst ``Reply.mk) (reply.getAppArgs ++ fields ++ [mkApp (mkConst ``Option.none [0]) (mkConst ``AbsCases.RootX)])

/-- The detail at a status that is known, for a reply that is `valueReply` or `anyReply` of an answer. -/
def detailAt (shown status : Expr) : MetaM Expr := do
  mkAppM (if shown.isAppOf ``valueReply then ``valueDetail else ``anyDetail) #[← mkAppM ``AnswerG.outcome #[shown.appArg!], status]

/-- **The literal**, without the rule left out. -/
def Way.read (shown : Expr) : Way → MetaM Expr
  | .together => do reduced (← coreOf shown)
  | .record => do
    let r ← withTransparency .all (whnf shown)
    unless r.isAppOfArity ``Reply.mk 8 do throwError "no record: {r}"
    -- Its parameters are in the type of the reply, as in the other ways.
    assemble shown (← (r.getAppArgs.extract 2 7).toList.mapM reduced)
  | .carry => do
    let first ← (parts.take 4).mapM fun f => do reduced (← mkAppM f #[shown])
    assemble shown (first ++ [← reduced (← detailAt shown first[3]!)])
  | .apart => do assemble shown (← parts.mapM fun f => do fresh (do reduced (← mkAppM f #[shown])))

/-- What each part gives for itself: its literal, or why it can't be read. The others don't depend on it. -/
def each (shown : Expr) : MetaM (List (Name × Except String Expr)) :=
  (parts ++ [``Reply.leftOut]).mapM fun f => do
    let e ← mkAppM f #[shown]
    return (f, ← tryCatchRuntimeEx (.ok <$> fresh (reduced e)) fun x => return .error (← x.toMessageData.toString))

end Cleap.Bridge.M120Read
