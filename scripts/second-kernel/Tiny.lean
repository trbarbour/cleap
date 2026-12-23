prelude

/-! The subject of the self-test of `second_kernel.py`: a module that imports nothing, so that its export is small. -/

set_option autoImplicit false

universe u

inductive T : Type where
  | leaf : T
  | node (a b : T) : T

noncomputable def T.swap (t : T) : T := T.rec T.leaf (fun _ _ a b => T.node b a) t

inductive Same {α : Sort u} (a : α) : α → Prop where
  | refl : Same a a

def two : T := T.node T.leaf T.leaf

theorem swap_leaf : Same T.leaf.swap T.leaf := Same.refl
theorem swap_node (a b : T) : Same (T.node a b).swap (T.node b.swap a.swap) := Same.refl

/-! A type that `con-ron` declines to judge: a mutual group with a function into the group. -/

mutual
inductive Pending : Type where
  | done : Pending
  | wait (next : T → Pending) : Pending
  | held (b : Held) : Pending
inductive Held : Type where
  | held (p : Pending) : Held
end

def given : Pending := Pending.wait (fun _ => Pending.done)
theorem given_same : Same given given := Same.refl

/-! An axiom that isn't one of Lean's. -/

axiom Assumed : Same T.leaf two
theorem assumed_two : Same T.leaf two := Assumed
