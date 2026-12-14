/-!
# Experiments.Prelude: what generated code targets (TASK-3x, "Prelude")

Independent of `KicsLean` on purpose: step 2c is reworking the core in parallel, and these
experiments must not depend on it. The node shape follows doc/DESIGN.md "Lifted types" in its
n-ary form (TASK-2c G1): `choice (i : ID) (ars : List Nat) (alts : Nat → α)`.

Generated code builds the five extra nodes only through the class `NonDet` and expands holes
only through the per-type `narrow` functions, so the node shape can later change in one place
(TASK-3x, "Prelude"). The one place in the generators that names the extra constructors is
`Experiments.Meta.Shape`.
-/

namespace Exp

/-- A path in the supply tree (D11). -/
abbrev Path := List Nat

/-- Choice and variable IDs (D11). Only the program namespace is modelled here. -/
inductive ID where
  | prog (p : Path)
  deriving DecidableEq, Repr, Inhabited

namespace ID

/-- The ID of the `t`-th argument hole of the variable `i` (D11: a variable owns the IDs
below its own). -/
def child (t : Nat) : ID → ID
  | prog p => prog (t :: p)

end ID

/-- A supply is a path (D11). -/
abbrev Supply := Path

namespace Supply

/-- The root supply. -/
def root : Supply := []

/-- The sub-supply for site `n` of a definition body. Distinct sites of one body get disjoint
sub-trees. -/
def site (n : Nat) (s : Supply) : Supply := n :: s

/-- The ID of a choice or variable created with supply `s`. -/
def id (s : Supply) : ID := .prog s

end Supply

/-- Stub constraint (TASK-3x: "a stub `Constraint`"); the real one belongs to step 2c. -/
inductive Constraint where
  | stub
  deriving DecidableEq, Repr, Inhabited

/-- The five extra constructors of every lifted type (D2), as a class. -/
class NonDet (α : Type) where
  /-- `choice i ars alts`: branch `k` is valid for `k < ars.length`; `ars[k]` is the arity of
  the constructor branch `k` builds (TASK-2c G1). -/
  choice : ID → List Nat → (Nat → α) → α
  fail : α
  hole : ID → α
  guard : ID → Constraint → α → α
  cut : α

/-- The continuation used at fuel 0: a hole still expands once, into `cut` children (D3). -/
def cutK {α β : Type} [NonDet β] : α → β := fun _ => NonDet.cut

/-- A binary program choice `a <|> b` (D2: `ars = [0, 0]`). Lifting both operands suspends
both (doc/DESIGN.md, Elaboration). -/
def choice2 {α : Type} [NonDet α] (i : ID) (a b : Unit → α) : α :=
  NonDet.choice i [0, 0] fun
    | 0 => a ()
    | 1 => b ()
    | _ => NonDet.fail

end Exp
