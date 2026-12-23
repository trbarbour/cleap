/-!
# A client of the stock implementation

It is in a file of its own because Lean 4.36.0 has no `FixGraph`.
-/

namespace Fixture

universe u v

/-- True only of the stock body of `fixF`, which it unfolds. Nothing in the interface says it, so a replay
over another body must refuse it. -/
theorem stock_body {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) :
    WellFounded.fixF F x a = (Classical.choice (WellFounded.FixGraph.nonempty F a)).val := rfl

end Fixture
