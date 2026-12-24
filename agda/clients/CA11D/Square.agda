{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D, the square of the two schedulers: more fuel and then the other order, or
-- the other order and then more fuel. Both runs may be cut.
module CA11D.Square where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10B.Provider
open import CA10B.Reader using (readᴿ; read-onceᴿ)
open import CA10B.Mirror using (mirror; same-label)
open import CA10E.Budgets using (place)
open import CA10E.Fuel using (within; within-reads)
open import CA10J.Linked
open import CA10J.RightFirst
open import CA10J.Progress
open import CA11D.Unique
open import CA11D.Maps

------------------------------------------------------------------------
-- For any tree and any earlier decisions. Here the labels are the tree's derivations,
-- so no source program, translation or certificate is needed.

module _ {A : Set} (n m : Nat) (p : n ≤ m) (δ : Decisions) (t : Tree A) {v : A} where

  grow-turn turn-grow : v ∈ answers (search n δ t) → v ∈ answers (searchᴿ m δ t)
  grow-turn x = to (mirror m δ t) (place (within n m p δ t) x)
  turn-grow x = place (withinᴿ n m p δ t) (to (mirror n δ t) x)

  tree-square : (x : v ∈ answers (search n δ t)) → grow-turn x ≡ turn-grow x
  tree-square = only-one (readᴿ m δ t) (read-onceᴿ m δ t) grow-turn turn-grow λ x →
    trans (trans (same-label m δ t (place (within n m p δ t) x)) (within-reads n m p δ t x))
          (sym (trans (within-readsᴿ n m p δ t (to (mirror n δ t) x)) (same-label n δ t x)))

------------------------------------------------------------------------
-- For a source program: the four sides, and the square as an instance of `square`

module _ (p : Linked) where

  grow-left : (n m : Nat) → n ≤ m → left-first p n ⇒ left-first p m
  grow-left n m q = keeping (place (fst (left-ordered p n m q))) (snd (left-ordered p n m q))

  grow-right : (n m : Nat) → n ≤ m → right-first p n ⇒ right-first p m
  grow-right n m q = keeping (place (fst (right-ordered p n m q))) (snd (right-ordered p n m q))

  turn : (n : Nat) → left-first p n ⇒ right-first p n
  turn n = keeping (to (mirror n [] (shape p))) (across-one-budget p n)

  turn-back : (n : Nat) → right-first p n ⇒ left-first p n
  turn-back n = keeping (from mirrored) λ m →
    trans (sym (across-one-budget p n (from mirrored m))) (cong (founded (right-first p n)) (to-from mirrored m))
    where
    mirrored : {v : Val (ty p)} → v ∈ answers (leftward p n) ≅ v ∈ answers (rightward p n)
    mirrored = mirror n [] (shape p)

  schedules-commute : (n m : Nat) (q : n ≤ m) {v : Val (ty p)} (x : v ∈ answers (leftward p n))
                    → move (turn m) (move (grow-left n m q) x) ≡ move (grow-right n m q) (move (turn n) x)
  schedules-commute n m q = square (grow-left n m q) (turn m) (turn n) (grow-right n m q)

  -- From the other corner.
  schedules-commute-back : (n m : Nat) (q : n ≤ m) {v : Val (ty p)} (x : v ∈ answers (rightward p n))
                         → move (turn-back m) (move (grow-right n m q) x) ≡ move (grow-left n m q) (move (turn-back n) x)
  schedules-commute-back n m q = square (grow-right n m q) (turn-back m) (turn-back n) (grow-left n m q)

  -- Which proof of `n ≤ m` is used makes no difference, and nothing is assumed of them.
  any-bound : (n m : Nat) (q q′ : n ≤ m) {v : Val (ty p)} (x : v ∈ answers (leftward p n)) → move (grow-left n m q) x ≡ move (grow-left n m q′) x
  any-bound n m q q′ = one-map (grow-left n m q) (grow-left n m q′)
