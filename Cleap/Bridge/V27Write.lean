import Cleap.Bridge.V24Decide

/-!
# Cleap.Bridge.V27Write: a quoted term read back, and its arm written (step V27.3)

doc/TASK-V27.md H5, H6. The validator of refusal G3's exception holds a unit's term and table as closed
expressions. `unquoteTm` and `unquoteOps` give the values back, and each answer is quoted again and compared
with what was read: whatever they return is what the expression says. `write` is the writer that the class hands
to the validator: from the term and the table alone, the arm that a level of the class has for them. The
validator compares it with the level's own (`PairGen.writtenArm`).

A rule that computes on a checked unit's term takes it from `checkedTm`, and never from the source again.
-/

namespace Cleap.Bridge.V27Write

open Lean Meta
open Cleap.Bridge.V23Term
open Cleap.Bridge.V23Arm
open Cleap.Bridge.V24Decide (Subject LevelTy)

/-! ## Reading a quotation -/

def unquoteTy : Expr → Option Ty
  | .const ``Ty.bool _ => some .bool
  | .const ``Ty.list _ => some .list
  | _ => none

/-- The place that `quoteIx` wrote, by its last argument alone. -/
def unquoteIx : (Γ : Cx) → (a : Ty) → Expr → Option (Ix Γ a)
  | [], _, _ => none
  | b :: Γ, a, e => match e.getAppFnArgs with
    | (``Ix.here, _) => if h : b = a then some (h ▸ .here) else none
    | (``Ix.there, #[_, _, _, i]) => .there <$> unquoteIx Γ a i
    | _ => none

/-- Reads what `quoteTm` wrote. The number bounds the nesting. -/
def unquoteGo : Nat → {Γ Δ : Cx} → (a : Ty) → Expr → Option (Tm Γ Δ a)
  | 0, _, _, _, _ => none
  | n + 1, Γ, Δ, a, e => match e.getAppFnArgs, a with
    | (``Tm.call, #[_, _, d]), .list => .call <$> d.nat?
    | (``Tm.ask, #[_, _, d]), .bool => .ask <$> d.nat?
    | (``Tm.bind, #[_, _, b, _, c, e]), a => do
      let b ← unquoteTy b
      return .bind (← unquoteGo n b c) (← unquoteGo n a e)
    | (``Tm.delay, #[_, _, b, _, c, e]), a => do
      let b ← unquoteTy b
      return .delay (← unquoteGo n b c) (← unquoteGo n a e)
    | (``Tm.read, #[_, _, _, i]), a => .read <$> unquoteIx Γ a i
    | (``Tm.run, #[_, _, _, i]), a => .run <$> unquoteIx Δ a i
    | (``Tm.select, #[_, _, c, e₁, e₂]), .list =>
      return .select (← unquoteGo n .bool c) (← unquoteGo n .list e₁) (← unquoteGo n .list e₂)
    | (``Tm.op0, #[_, _, f]), .list => .op0 <$> f.nat?
    | (``Tm.op1, #[_, _, f, x]), .list => return .op1 (← f.nat?) (← unquoteGo n .list x)
    | (``Tm.op2, #[_, _, f, x, y]), .list =>
      return .op2 (← f.nat?) (← unquoteGo n .list x) (← unquoteGo n .list y)
    | _, _ => none

/-- **The term that a quotation is of** (H6): `none` unless quoting the answer gives the expression. -/
def unquoteTm (e : Expr) : Option (Tm [] [] .list) := do
  let t ← unquoteGo depthLimit .list e
  guard (quoteTm t == e)
  return t

/-- **The table that an expression over the frame's locals is**, likewise. -/
def unquoteOps (F : Frame) (e : Expr) : Option OpTab := do
  let_expr V21Occ.Ops.ofLists _ _ l₀ l₁ l₂ := e | none
  let list (l : Expr) : Option (Array Expr) := do return (← l.listLit?).2.toArray
  let T : OpTab := { ops0 := ← list l₀, ops1 := ← list l₁, ops2 := ← list l₂ }
  guard (F.quoteOps T == e)
  return T

/-- The term of a checked unit, for a rule that computes on it. -/
def checkedTm (c : Cleap.Meta.PairGen.CheckedUnit) : Except String (Tm [] [] .list) :=
  match unquoteTm c.term with
  | some t => .ok t
  | none => .error s!"the term of `{c.level}` is not of `List.filter`'s class"

/-! ## Writing -/

/-- The results that an operation's body uses, from left to right, by how many binders are around it. `none`
where one stands under a binder, or in anything but an application. -/
def uses : Expr → Option (List Nat)
  | .bvar i => some [i]
  | .app f a => return (← uses f) ++ (← uses a)
  | e => if e.hasLooseBVars then none else some []

/-- **Whether an operation of `n` results uses each of them once, in order.** Written with one that doesn't, an
arm would make a call more or less often than its term says. -/
def usesOnce (n : Nat) (f : Expr) : Bool := go n f
where
  go : Nat → Expr → Bool
    | m + 1, .lam _ _ b _ => go m b
    | 0, b => uses b == some (List.range n).reverse
    | _, _ => false

/-- **The class's writer. Trusted** (H5): the `cons` arm of unit `u` for this term and this table, as a closed
function of the level's seven parameters, the head and the tail. It reads the level's type, and nothing of its
body. Each call of the term is written once: `emit` writes every part of a term once, and an operation takes its
results once each. The table is over the element type, its instance and the head alone, so no operation can
hide a call at a site of the step's supply. -/
def write (u : Subject) (term table : Expr) : MetaM Expr := do
  let some e := unquoteTm term | throwError "the term handed over is not one of the class"
  forallBoundedTelescope (← getConstInfo u.G).type (some 7) fun xs _ => do
    let #[α, inst, k, lvl, s, p, x] := xs | throwError "`{u.G}` doesn't take seven parameters"
    withLocalDeclD `h α fun h => do withLocalDeclD `t (← inferType x) fun t => do
      let F : Frame := { G := u.G, M := u.matcher, α, inst, k, lvl, s, p, h, t }
      let some T := unquoteOps F (table.beta #[α, inst, h]) |
        throwError "the table handed over is not one of the class"
      unless T.ops0.all (usesOnce 0) && T.ops1.all (usesOnce 1) && T.ops2.all (usesOnce 2) do
        throwError "the table handed over has an operation that doesn't use each of its results once"
      mkLambdaFVars (xs ++ #[h, t]) (← ofExcept (F.emit T e))

end Cleap.Bridge.V27Write
