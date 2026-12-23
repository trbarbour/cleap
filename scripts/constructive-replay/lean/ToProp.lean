/-! The control for `ToData.lean`: the same term, into a proposition. Accepted by every version. -/

theorem toProp {α : Sort u} {r : α → α → Prop} {C : α → Prop}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a
