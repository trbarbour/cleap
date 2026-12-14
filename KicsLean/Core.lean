/-!
# KicsLean.Core: IDs, supplies, constraints and the lifted types

Prototype step 1 (doc/TASK.md). Everything here is written by hand: it is what the
transformation of later steps is meant to generate.

Traceability: requirement and decision names (L*, D*) refer to doc/DESIGN.md; B* refer to
the fixed decisions of doc/TASK.md.
-/

namespace KicsLean

/-! ## Paths, IDs and supplies (B2, B3, B4; D11) -/

/-- A path names a node of the supply tree. Extending a path conses, so it is O(1) and
prefixes are shared (B2). -/
abbrev Path := List Nat

/-- Choice and variable IDs. Only the program namespace exists in this milestone (B2). -/
inductive ID where
  | prog (p : Path)
  deriving DecidableEq, Repr, Inhabited, Hashable

instance : BEq ID := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq ID where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace ID

/-- The path of an ID. -/
def path : ID → Path
  | prog p => p

/-- The ID of the `k`-th argument hole of the variable `i` (B4): `k :: p`. -/
def child (k : Nat) : ID → ID
  | prog p => prog (k :: p)

end ID

/-- A supply is a path (B3). -/
abbrev Supply := Path

namespace Supply

/-- The root supply `s₀`. -/
def root : Supply := []

/-- `split s = (0 :: s, 1 :: s)` (B3). -/
def split (s : Supply) : Supply × Supply := (0 :: s, 1 :: s)

/-- Take an ID from a supply. Per B3 the supply must never be split afterwards; the
lifted code and the test programs respect this by construction (each call site splits
first and uses one half as the ID). -/
def id (s : Supply) : ID := .prog s

end Supply

/-! ## Decisions and constraints (B5, B6) -/

/-- A decision for one ID (B5, C1). For a binary `choice`, `ctor 0 a` is left and `ctor 1 a`
right; for a variable, `ctor k a` builds constructor `k`, whose `a` arguments are the holes
`0 :: p`, …, `(a - 1) :: p`. `alias j` makes a variable equal to `j`.

The arity is recorded by whoever creates the decision (C1): `bindHole` knows the type it
binds, and narrowing puts the arities of both constructors on its `choice` node, from where
the search copies them when it decides the choice. The search needs the arity to merge two
decided variables (C2) and to walk a term for the occurs check (C3). -/
inductive Decision where
  | ctor (index arity : Nat)
  | alias (j : ID)
  deriving DecidableEq, Repr, Inhabited

/-- A list of bindings, as produced by `=:=` (B6, B8). -/
abbrev Binds := List (ID × Decision)

/-- Constraints carried by `guard` (B6). `atom` is a stub for the constraint theories of
step 5 and is never produced in this milestone. -/
inductive Constraint where
  | bind (bs : Binds)
  | atom (a : Unit)
  deriving DecidableEq, Repr, Inhabited

/-! ## Suspensions (B1, D4) -/

/-- Suspended children of `choice` (B1). An abbreviation, so that recursion through
`l ()` stays structural. `Thunk` is only measured (M2, in `Bench.lean`). -/
abbrev Susp (α : Type) := Unit → α

/-- The arities of the constructors that the left and right branch of a `choice` build,
when the choice is the narrowing of a variable (C1). The search records them in the
`ctor` decisions it creates for the choice. A choice that is not a narrowing (`coin`)
carries `(0, 0)`; its ID is never a variable, so its arities are never read. -/
abbrev Arities := Nat × Nat

/-! ## Lifted types (D2)

Each type has its original constructors, plus `choice`, `fail`, `hole`, `guard` and
`cut`. Constructor order matters: the index of a constructor is its decision number
(B5), so `Bool.L` lists `false` before `true`, as Lean's `Bool` does. -/

/-- Lifted `Bool`. -/
inductive Bool.L where
  | false
  | true
  | choice (i : ID) (ar : Arities) (l r : Susp Bool.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : Bool.L)
  | cut

/-- Lifted Peano numbers. -/
inductive N.L where
  | zero
  | succ (n : N.L)
  | choice (i : ID) (ar : Arities) (l r : Susp N.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : N.L)
  | cut

/-- Lifted lists. The element type `α` is itself a lifted type. -/
inductive List.L (α : Type) where
  | nil
  | cons (head : α) (tail : List.L α)
  | choice (i : ID) (ar : Arities) (l r : Susp (List.L α))
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : List.L α)
  | cut

/-- Lifted pairs (C7): one constructor `mk` of arity 2, plus the five extra constructors. -/
inductive Pair.L (α β : Type) where
  | mk (fst : α) (snd : β)
  | choice (i : ID) (ar : Arities) (l r : Susp (Pair.L α β))
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : Pair.L α β)
  | cut

/-! ## The `NonDet` class (D2) -/

/-- The five extra constructors, available at every lifted type. -/
class NonDet (α : Type) where
  choice : ID → Arities → Susp α → Susp α → α
  fail : α
  hole : ID → α
  guard : ID → Constraint → α → α
  cut : α

instance : NonDet Bool.L := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance : NonDet N.L := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance {α : Type} : NonDet (List.L α) := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance {α β : Type} : NonDet (Pair.L α β) := ⟨.choice, .fail, .hole, .guard, .cut⟩

/-- The continuation used at fuel 0: every expansion of a hole is `cut` (B9). -/
def cutK {α β : Type} [NonDet β] : α → β := fun _ => NonDet.cut

/-! ## Narrowing one constructor level (B4, B5, B9)

`narrow i k` expands the hole `i` into a `choice` with the hole's own ID; branch `k`
builds constructor `k` with argument holes `0 :: p`, `1 :: p`, … and continues with the
next fuel level `k`. The choice carries the arities of the two constructors (C1). -/

/-- Narrow a `Bool.L` hole. -/
def Bool.L.narrow {β : Type} [NonDet β] (i : ID) (k : Bool.L → β) : β :=
  NonDet.choice i (0, 0) (fun _ => k .false) (fun _ => k .true)

/-- Narrow an `N.L` hole. -/
def N.L.narrow {β : Type} [NonDet β] (i : ID) (k : N.L → β) : β :=
  NonDet.choice i (0, 1) (fun _ => k .zero) (fun _ => k (.succ (.hole (i.child 0))))

/-- Narrow a `List.L` hole. The head hole is a hole of the element type. -/
def List.L.narrow {α β : Type} [NonDet α] [NonDet β] (i : ID) (k : List.L α → β) : β :=
  NonDet.choice i (0, 2) (fun _ => k .nil)
    (fun _ => k (.cons (NonDet.hole (i.child 0)) (.hole (i.child 1))))

/-! ## Primitives (B3) -/

/-- `coin s = choice (id s) 0 1`. -/
def coin (s : Supply) : N.L := .choice s.id (0, 0) (fun _ => .zero) (fun _ => .succ .zero)

/-- A fresh logic variable. -/
def free {α : Type} [NonDet α] (s : Supply) : α := NonDet.hole s.id

/-! ## Conversions for tests -/

namespace N.L

/-- The Peano numeral for `n`. -/
def ofNat : Nat → N.L
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

/-- A ground normal value as a `Nat`; `none` if it contains anything else. -/
def toNat? : N.L → Option Nat
  | .zero => some 0
  | .succ n => (toNat? n).map (· + 1)
  | _ => none

end N.L

namespace Bool.L

/-- The lifted value of a `Bool`. -/
def ofBool : Bool → Bool.L
  | Bool.false => .false
  | Bool.true => .true

/-- A ground normal value as a `Bool`. -/
def toBool? : Bool.L → Option Bool
  | .false => some Bool.false
  | .true => some Bool.true
  | _ => none

end Bool.L

end KicsLean
