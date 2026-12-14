/-!
# Experiments.Placeholders: the skeleton-side placeholders (X1; D6, D7)

A `logic def` body is elaborated at plain types against these constants (D6). They are opaque:
`Logic.choice` never unfolds during elaboration, so `decide` and `rfl` cannot prove facts about a
skeleton that the lifted program does not satisfy, and two occurrences with different site
numbers are not definitionally equal (doc/DESIGN.md, Elaboration).

`Logic.choice` has a left-returning implementation, as the design says; `Logic.failed` and
`Logic.free` have none and require `[Nonempty α]`, so `failed` at an empty type is not
expressible (a stated restriction).
-/

universe u

namespace Logic

/-- `a <|> b` inside a `logic def`, at site `n`. The right operand is suspended. -/
opaque choice {α : Type u} (n : Nat) (a : α) (b : Unit → α) : α := a

/-- `failed` inside a `logic def`. -/
noncomputable opaque failed {α : Type u} [Nonempty α] : α

/-- `free` inside a `logic def`: a fresh logic variable. -/
noncomputable opaque free {α : Type u} [Nonempty α] : α

end Logic
