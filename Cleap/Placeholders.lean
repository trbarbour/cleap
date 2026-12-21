theorem CleapLibraryModule.Cleap.Placeholders.runtime : True := trivial
/-!
# Cleap.Placeholders: the skeleton-side placeholders (D6, D7; TASK-3y Y2, "Placeholders")

A logic definition is elaborated at plain types against these constants (D6). They are opaque:
`Logic.choice` never unfolds during elaboration, so `decide` and `rfl` can't prove facts about a
skeleton that the lifted program doesn't satisfy, and two occurrences with different site
numbers are not definitionally equal (doc/DESIGN.md, Elaboration; tested in step 3x).

The names are those of the experiments (`Experiments/Placeholders.lean`), as the brief asks, so
`Cleap` and `Experiments` can't be imported into one module.
-/

universe u

namespace Logic

/-- `a <|> b` inside a logic definition, at site `n`. The right operand is suspended. -/
opaque choice {α : Type u} (n : Nat) (a : α) (b : Unit → α) : α := a

/-- `failed` inside a logic definition. -/
noncomputable opaque failed {α : Type u} [Nonempty α] : α

/-- `free` inside a logic definition: a fresh logic variable. -/
noncomputable opaque free {α : Type u} [Nonempty α] : α

/-- `a =:= b` inside a logic definition: equational constraint, `true` when the operands unify
(D10). Lifted to `KicsLean.unify` with the guard ID from the site's supply (TASK-3i I2). -/
opaque unify {α : Type u} (a b : α) : Bool := true

/-- `b &> x` inside a logic definition: `x` when `b` is `true`, failure otherwise. Lifted to
`KicsLean.ensure.L` (TASK-3i I2). -/
opaque ensure {α : Type u} (b : Bool) (x : α) : α := x

/-- The relation of `atom!` after its macro normalises it: `≤ 0` or `= 0` (step C3d). -/
inductive Rel where
  | le
  | eq

/-- The linear expression of `atom!`, as its macro writes it: coefficient and operand pairs in
written order, then the constant (step C3d). -/
inductive Lin (α : Type u) where
  | nil (k : Int)
  | cons (c : Int) (x : α) (rest : Lin α)

/-- `atom!(lhs rel rhs)` inside a logic definition: a linear integer atom over Peano operands,
`Σ c · x + k rel 0` (D37; step C3d). Lifted to `KicsLean.linAtom` with the guard ID from the
site's supply. -/
opaque atom {α : Type u} (r : Rel) (l : Lin α) : Bool := true

end Logic
