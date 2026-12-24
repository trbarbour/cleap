module

public import KicsLean.Instances
import KicsLean.Printing
public theorem CleapLibraryModule.KicsLean.Core.runtime : True := trivial
/-!
# KicsLean.Core: IDs, supplies, constraints and the lifted types

Prototype step 1 (doc/TASK.md). Everything here is written by hand: it is what the
transformation of later steps is meant to generate.

Traceability: requirement and decision names (L*, D*) refer to doc/DESIGN.md; B* refer to
the fixed decisions of doc/TASK.md.

**What this module promises** (step I20, `doc/TASK-I20.md` N1, N2). The data types with their
constructors are public by nature, and so are the abbreviations `Path`, `Supply`, `Program` and `Binds`. Every
function is hidden and has a law that says all of it: `ID.beq_iff`, `ID.child_eq`, `Supply.root_eq`,
`Supply.split_eq`, `Supply.id_eq`, `cutK_eq`, `narrow_branches` for each lifted type, `coin_branches`,
`free_eq`, `N.L.toNat?_eq_some_iff`, `Bool.L.toBool?_eq_some_iff`, and the equations of `ofNat` and
`ofBool`. The instances of `NonDet` are exposed: see there. A legacy client sees every body.
-/

public section

namespace KicsLean

-- The printers derived below use these and not core's, which have axioms on Lean 4.36.0 (step I17, L13).
-- Equal to core's, and local to this file.
attribute [local instance 2000] Printing.reprAtoms Printing.reprInt
attribute [local instance high] Printing.reprList Printing.reprPair

/-! ## Paths, IDs and supplies (B2, B3, B4; D11) -/

/-- A path names a node of the supply tree. Extending a path conses, so it is O(1) and
prefixes are shared (B2). -/
abbrev Path := List Nat

/-- Choice and variable IDs. Only the program namespace exists in this milestone (B2).

`arg t i` is the `t`-th argument hole of the variable `i` (B4, written `t :: i` in the
briefs). Step 2c (doc/TASK-2c.md) separates argument holes from supply IDs: with plain
paths, the argument hole `0 :: p` of a variable `p` and a variable drawn from the supply
`0 :: p` were the same ID, so a decision map could not tell an orphaned argument entry
from a root variable (G8). The design's rule that a variable owns the IDs below it (Supply
and IDs) now holds by construction. -/
inductive ID where
  | prog (p : Path)
  | arg (t : Nat) (i : ID)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Equality of IDs as a Boolean function by recursion on the ID. Decision maps compare with it and not with
`decide (a = b)`: a derived decision carries a proof, and on Lean 4.36.0 the kernel's time and memory for a
closed run then grow tenfold with each argument hole of a chain (step I17, `t4_large` in
`Cleap/Tests/ExactStore.lean`). -/
def ID.beq : ID → ID → Bool
  | .prog p, .prog q => pathBeq p q
  | .arg t i, .arg u j => Nat.beq t u && ID.beq i j
  | .prog _, .arg _ _ => false
  | .arg _ _, .prog _ => false
where
  /-- Equality of the paths of program sites. -/
  pathBeq : Path → Path → Bool
  | [], [] => true
  | m :: p, n :: q => Nat.beq m n && pathBeq p q
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Both halves of a conjunction, without axioms (core's `Bool.and_eq_true` uses `propext`). -/
private theorem both : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

private theorem ID.eq_of_pathBeq : ∀ {p q : Path}, ID.beq.pathBeq p q = true → p = q
  | [], [], _ => rfl
  | m :: _, _ :: _, h => match Nat.eq_of_beq_eq_true (both h).1 with
    | rfl => congrArg (m :: ·) (ID.eq_of_pathBeq (both h).2)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem ID.eq_of_beq : ∀ {a b : ID}, ID.beq a b = true → a = b
  | .prog _, .prog _, h => congrArg ID.prog (ID.eq_of_pathBeq h)
  | .arg t _, .arg _ _, h => match Nat.eq_of_beq_eq_true (both h).1 with
    | rfl => congrArg (ID.arg t) (ID.eq_of_beq (both h).2)
  | .prog _, .arg _ _, h => nomatch h
  | .arg _ _, .prog _, h => nomatch h

private theorem beq_nat : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_nat n

private theorem ID.pathBeq_self : ∀ p : Path, ID.beq.pathBeq p p = true
  | [] => rfl
  | m :: p => by show (Nat.beq m m && ID.beq.pathBeq p p) = true; rw [beq_nat, ID.pathBeq_self p]; rfl

theorem ID.beq_self : ∀ a : ID, ID.beq a a = true
  | .prog p => ID.pathBeq_self p
  | .arg t i => by show (Nat.beq t t && ID.beq i i) = true; rw [beq_nat, ID.beq_self i]; rfl

instance : BEq ID := ⟨ID.beq⟩
instance : LawfulBEq ID where
  eq_of_beq := ID.eq_of_beq
  rfl := ID.beq_self _

theorem ID.beq_of_ne {a b : ID} (h : a ≠ b) : (a == b) = false :=
  match e : a == b with
  | true => absurd (ID.eq_of_beq e) h
  | false => rfl

theorem ID.beq_iff {a b : ID} : ID.beq a b = true ↔ a = b := ⟨ID.eq_of_beq, fun h => h ▸ ID.beq_self a⟩

namespace ID

/-- The ID of the `t`-th argument hole of the variable `i` (B4). -/
def child (t : Nat) (i : ID) : ID := .arg t i

theorem child_eq (t : Nat) (i : ID) : i.child t = .arg t i := by rfl

end ID

/-- A supply is a path (B3). -/
abbrev Supply := Path

namespace Supply

/-- The root supply `s₀`. -/
def root : Supply := []

theorem root_eq : root = [] := by rfl

/-- `split s = (0 :: s, 1 :: s)` (B3). -/
def split (s : Supply) : Supply × Supply := (0 :: s, 1 :: s)

theorem split_eq (s : Supply) : s.split = (0 :: s, 1 :: s) := by rfl

/-- Take an ID from a supply. Per B3 the supply must never be split afterwards; the
lifted code and the test programs respect this by construction (each call site splits
first and uses one half as the ID). -/
def id (s : Supply) : ID := .prog s

theorem id_eq (s : Supply) : s.id = .prog s := by rfl

end Supply

/-- A program: fuel and supply to a lifted value. It is here, below the search, because the meaning of a
program says nothing of a search (step I22, `doc/TASK-I22.md` N1). -/
abbrev Program (α : Type) := Nat → Supply → α

/-! ## Decisions and constraints (B5, B6) -/

/-- A decision for one ID (B5, C1, G1). For a `choice`, `ctor k a` selects branch `k`,
whose constructor has arity `a`; for a variable, `ctor k a` builds constructor `k`, whose
`a` arguments are the holes `arg 0 i`, …, `arg (a - 1) i`. `alias j` makes a variable
equal to `j`.

The arity is recorded by whoever creates the decision (C1): `bindK` knows the type it
binds, and narrowing puts the arity of every constructor on its `choice` node, from where
the search copies it when it decides the choice. -/
inductive Decision where
  | ctor (index arity : Nat)
  | alias (j : ID)
  deriving DecidableEq, Repr, Inhabited

/-- A list of bindings, as produced by `=:=` (B6, B8). -/
abbrev Binds := List (ID × Decision)

/-- The relation of a linear atom: `≤ 0` or `= 0` (K1 of doc/TASK-C3a.md). -/
inductive LinRel where
  | le
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- **The payload of a theory atom** (K1 of doc/TASK-C3a.md, D37): a linear integer atom over
IDs, `Σ c · x + const ≤ 0` or `= 0`. Each term is an ID and its coefficient; an ID may occur more
than once, and its occurrences add. What it means and how it is checked live in one module,
`KicsLean.AtomTheory` (K2); elsewhere it is opaque. -/
structure LinAtom where
  terms : List (ID × Int)
  const : Int
  rel : LinRel
  deriving DecidableEq, Repr, Inhabited

/-- Constraints carried by `guard` (B6). `bind` holds bindings; `atom` holds a theory atom
(D37). The binding-only search and `sem` give an atom no meaning: it fails, as the stub of
earlier steps did. The branch search of `KicsLean.Branch` posts it and checks it at the leaf. -/
inductive Constraint where
  | bind (bs : Binds)
  | atom (a : LinAtom)
  deriving DecidableEq, Repr, Inhabited

/-! ## Lifted types (D2)

Each type has its original constructors, plus `choice`, `fail`, `hole`, `guard` and
`cut`. A `choice` is n-ary (G1): `choice i ars alts` has branch `k` for `k < ars.length`,
built by `alts k`, and `ars[k]` is the arity of that branch's constructor. A program
choice has `ars = [0, 0]`. The function field is the suspension (B1, D4): recursion
through `alts k` stays structural. Constructor order matters: the index of a constructor is its decision number
(B5), so `Bool.L` lists `false` before `true`, as Lean's `Bool` does. -/

/-- Lifted `Bool`. -/
inductive Bool.L where
  | false
  | true
  | choice (i : ID) (ars : List Nat) (alts : Nat → Bool.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : Bool.L)
  | cut

/-- Lifted Peano numbers. -/
inductive N.L where
  | zero
  | succ (n : N.L)
  | choice (i : ID) (ars : List Nat) (alts : Nat → N.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : N.L)
  | cut

/-- Lifted lists. The element type `α` is itself a lifted type. -/
inductive List.L (α : Type) where
  | nil
  | cons (head : α) (tail : List.L α)
  | choice (i : ID) (ars : List Nat) (alts : Nat → List.L α)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : List.L α)
  | cut

/-- Lifted pairs (C7): one constructor `mk` of arity 2, plus the five extra constructors. -/
inductive Pair.L (α β : Type) where
  | mk (fst : α) (snd : β)
  | choice (i : ID) (ars : List Nat) (alts : Nat → Pair.L α β)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : Pair.L α β)
  | cut

/-- A plain three-constructor type (test N1, G2). -/
inductive Color where
  | red
  | green
  | blue
  deriving DecidableEq, Repr

/-- Lifted `Color`. -/
inductive Color.L where
  | red
  | green
  | blue
  | choice (i : ID) (ars : List Nat) (alts : Nat → Color.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : Color.L)
  | cut

/-! ## The `NonDet` class (D2) -/

/-- The five extra constructors, available at every lifted type. -/
class NonDet (α : Type) where
  choice : ID → List Nat → (Nat → α) → α
  fail : α
  hole : ID → α
  guard : ID → Constraint → α → α
  cut : α

/-! A law of the class says `NonDet.choice`, and a program over `N.L` says `N.L.choice`. The two must be
the same to a client's types, so the bodies of these instances are exposed (step I20), as Lean does
with an `instance` unless told otherwise. The instances of `KicsLean.Branch`, `Legal`, `KeyShape`,
`SortedSearch` and `SplitComplete` at a lifted type don't type-check without them. -/

instance : NonDet Bool.L := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance : NonDet N.L := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance {α : Type} : NonDet (List.L α) := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance {α β : Type} : NonDet (Pair.L α β) := ⟨.choice, .fail, .hole, .guard, .cut⟩
instance : NonDet Color.L := ⟨.choice, .fail, .hole, .guard, .cut⟩

/-- The continuation used at fuel 0: every expansion of a hole is `cut` (B9). -/
def cutK {α β : Type} [NonDet β] : α → β := fun _ => NonDet.cut

theorem cutK_eq {α β : Type} [NonDet β] (x : α) : (cutK x : β) = NonDet.cut := by rfl

/-! ## Narrowing one constructor level (B4, B5, B9, G2)

`narrow i k` expands the hole `i` into a `choice` with the hole's own ID and one branch
per constructor of the hole's type (G2). Branch `k` builds constructor `k` with argument
holes `arg 0 i`, `arg 1 i`, … and continues with the next fuel level `k`. The choice
carries the arity of every constructor (C1). Indices beyond the branches fail; the search
and `sem` never follow them.

A law `narrow_branches` states the branches one by one, so a client never depends on how the function
that holds them is written. -/

/-- Narrow a `Bool.L` hole. -/
def Bool.L.narrow {β : Type} [NonDet β] (i : ID) (k : Bool.L → β) : β :=
  NonDet.choice i [0, 0] fun
    | 0 => k .false
    | 1 => k .true
    | _ => NonDet.fail

theorem Bool.L.narrow_branches {β : Type} [NonDet β] (i : ID) (k : Bool.L → β) :
    ∃ alts, Bool.L.narrow i k = NonDet.choice i [0, 0] alts ∧ alts 0 = k .false ∧ alts 1 = k .true ∧
      ∀ n, alts (n + 2) = NonDet.fail :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl⟩

/-- Narrow an `N.L` hole. -/
def N.L.narrow {β : Type} [NonDet β] (i : ID) (k : N.L → β) : β :=
  NonDet.choice i [0, 1] fun
    | 0 => k .zero
    | 1 => k (.succ (.hole (i.child 0)))
    | _ => NonDet.fail

theorem N.L.narrow_branches {β : Type} [NonDet β] (i : ID) (k : N.L → β) :
    ∃ alts, N.L.narrow i k = NonDet.choice i [0, 1] alts ∧ alts 0 = k .zero ∧
      alts 1 = k (.succ (.hole (i.child 0))) ∧ ∀ n, alts (n + 2) = NonDet.fail :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl⟩

/-- Narrow a `List.L` hole. The head hole is a hole of the element type. -/
def List.L.narrow {α β : Type} [NonDet α] [NonDet β] (i : ID) (k : List.L α → β) : β :=
  NonDet.choice i [0, 2] fun
    | 0 => k .nil
    | 1 => k (.cons (NonDet.hole (i.child 0)) (.hole (i.child 1)))
    | _ => NonDet.fail

theorem List.L.narrow_branches {α β : Type} [NonDet α] [NonDet β] (i : ID) (k : List.L α → β) :
    ∃ alts, List.L.narrow i k = NonDet.choice i [0, 2] alts ∧ alts 0 = k .nil ∧
      alts 1 = k (.cons (NonDet.hole (i.child 0)) (.hole (i.child 1))) ∧ ∀ n, alts (n + 2) = NonDet.fail :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl⟩

/-- Narrow a `Pair.L` hole: one branch, since pairs have one constructor (G2). This
replaces the guard of doc/reports/REPORT-2.md, finding 9. -/
def Pair.L.narrow {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] (i : ID)
    (k : Pair.L α β → γ) : γ :=
  NonDet.choice i [2] fun
    | 0 => k (.mk (NonDet.hole (i.child 0)) (NonDet.hole (i.child 1)))
    | _ => NonDet.fail

theorem Pair.L.narrow_branches {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] (i : ID)
    (k : Pair.L α β → γ) :
    ∃ alts, Pair.L.narrow i k = NonDet.choice i [2] alts ∧
      alts 0 = k (.mk (NonDet.hole (i.child 0)) (NonDet.hole (i.child 1))) ∧ ∀ n, alts (n + 1) = NonDet.fail :=
  ⟨_, rfl, rfl, fun _ => rfl⟩

/-- Narrow a `Color.L` hole: three branches. -/
def Color.L.narrow {β : Type} [NonDet β] (i : ID) (k : Color.L → β) : β :=
  NonDet.choice i [0, 0, 0] fun
    | 0 => k .red
    | 1 => k .green
    | 2 => k .blue
    | _ => NonDet.fail

theorem Color.L.narrow_branches {β : Type} [NonDet β] (i : ID) (k : Color.L → β) :
    ∃ alts, Color.L.narrow i k = NonDet.choice i [0, 0, 0] alts ∧ alts 0 = k .red ∧
      alts 1 = k .green ∧ alts 2 = k .blue ∧ ∀ n, alts (n + 3) = NonDet.fail :=
  ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Primitives (B3) -/

/-- `coin s = choice (id s) 0 1`, a program choice (`ars = [0, 0]`). -/
def coin (s : Supply) : N.L :=
  .choice s.id [0, 0] fun
    | 0 => .zero
    | 1 => .succ .zero
    | _ => .fail

theorem coin_branches (s : Supply) :
    ∃ alts, coin s = .choice s.id [0, 0] alts ∧ alts 0 = .zero ∧ alts 1 = .succ .zero ∧
      ∀ n, alts (n + 2) = .fail :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl⟩

/-- A fresh logic variable. -/
def free {α : Type} [NonDet α] (s : Supply) : α := NonDet.hole s.id

theorem free_eq {α : Type} [NonDet α] (s : Supply) : (free s : α) = NonDet.hole s.id := by rfl

/-! ## Conversions for tests -/

namespace N.L

/-- The Peano numeral for `n`. -/
def ofNat : Nat → N.L
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

theorem ofNat_zero : ofNat 0 = .zero := by rfl

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = .succ (ofNat n) := by rfl

/-- A ground normal value as a `Nat`; `none` if it contains anything else. -/
def toNat? : N.L → Option Nat
  | .zero => some 0
  | .succ n => (toNat? n).map (· + 1)
  | _ => none

private theorem toNat?_ofNat : ∀ n : Nat, (ofNat n).toNat? = some n
  | 0 => rfl
  | n + 1 => congrArg (Option.map (· + 1)) (toNat?_ofNat n)

private theorem of_map_succ : ∀ {o : Option Nat} {n : Nat}, o.map (· + 1) = some n →
    ∃ m, o = some m ∧ n = m + 1
  | some m, _, h => ⟨m, rfl, (Option.some.inj h).symm⟩

private theorem eq_ofNat : ∀ {x : N.L} {n : Nat}, x.toNat? = some n → x = ofNat n
  | .zero, _, h => Option.some.inj h ▸ rfl
  | .succ _, _, h => match of_map_succ h with
    | ⟨_, e, hn⟩ => hn ▸ congrArg N.L.succ (eq_ofNat e)

/-- The numerals are the values that have a number. -/
theorem toNat?_eq_some_iff {x : N.L} {n : Nat} : x.toNat? = some n ↔ x = ofNat n :=
  ⟨eq_ofNat, fun h => h ▸ toNat?_ofNat n⟩

end N.L

namespace Bool.L

/-- The lifted value of a `Bool`. -/
def ofBool : Bool → Bool.L
  | Bool.false => .false
  | Bool.true => .true

theorem ofBool_false : ofBool Bool.false = .false := by rfl

theorem ofBool_true : ofBool Bool.true = .true := by rfl

/-- A ground normal value as a `Bool`. -/
def toBool? : Bool.L → Option Bool
  | .false => some Bool.false
  | .true => some Bool.true
  | _ => none

theorem toBool?_eq_some_iff {x : Bool.L} {b : Bool} : x.toBool? = some b ↔ x = ofBool b := by
  match x, b with
  | .false, Bool.false | .true, Bool.true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | .false, Bool.true | .true, Bool.false => exact ⟨nofun, nofun⟩
  | .choice _ _ _, Bool.false | .choice _ _ _, Bool.true | .fail, Bool.false | .fail, Bool.true | .hole _, Bool.false
  | .hole _, Bool.true | .guard _ _ _, Bool.false | .guard _ _ _, Bool.true | .cut, Bool.false | .cut, Bool.true =>
    exact ⟨nofun, nofun⟩

end Bool.L

end KicsLean
