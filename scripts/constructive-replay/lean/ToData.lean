/-!
# The restriction of Lean 4.38, in its smallest form

Accepted up to 4.37.1. In 4.38 the recursor of a recursive proposition has no universe for its motive, so
this doesn't typecheck. `ToProp.lean` is the control.
-/

def toData {α : Sort u} {r : α → α → Prop} {C : α → Type v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a
