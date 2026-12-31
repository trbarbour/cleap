{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: "y isn't 1" with x up to 2 has a single guard, (1 , 1), but the request doesn't write it as
-- an exclusion, so `select` refuses. The other refused request has none at all. No other module imports this.
module CA36A.Others where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA35B.Language
open import CA36A.Caller
open import CA36A.Select
open import CA36A.Wider

data Way : Set where
  names none : Way
  guard      : Nat → Nat → Way

Accepted : {r : Request} {b : Nat} → Selected r b → Set
Accepted (inl _) = ⊤
Accepted (inr _) = ⊥

way : (r : Request) (b : Nat) → Way
way r b = by (decide (meant r) b)
  where
  by : Named (meant r) b ⊎ Single (meant r) b ⊎ (No-names (meant r) b × ((u v : Nat) → Guarded-by (meant r) b u v → ⊥)) → Way
  by (inl _)       = names
  by (inr (inl g)) = guard (Single.u g) (Single.v g)
  by (inr (inr _)) = none

unwritten : way (y-differs 1 ∷ []) 2 ≡ guard 1 1
unwritten = refl

-- Said branch by branch, the same question has a plan here, in either order.
written : ((x y : Nat) → x ≤ 2 → y ≤ x → meant (not-both 2 1 ∷ not-both 1 1 ∷ []) x y ≡ meant (y-differs 1 ∷ []) x y)
        × (Accepted (select (not-both 2 1 ∷ not-both 1 1 ∷ []) 2) × Accepted (select (not-both 1 1 ∷ not-both 2 1 ∷ []) 2))
written = same , tt , tt
  where
  same : (x y : Nat) → x ≤ 2 → y ≤ x → meant (not-both 2 1 ∷ not-both 1 1 ∷ []) x y ≡ meant (y-differs 1 ∷ []) x y
  same zero                zero                _ _ = refl
  same zero                (suc y)             _ h = ⊥-elim h
  same (suc zero)          zero                _ _ = refl
  same (suc zero)          (suc zero)          _ _ = refl
  same (suc zero)          (suc (suc y))       _ h = ⊥-elim h
  same (suc (suc zero))    zero                _ _ = refl
  same (suc (suc zero))    (suc zero)          _ _ = refl
  same (suc (suc zero))    (suc (suc zero))    _ _ = refl
  same (suc (suc zero))    (suc (suc (suc y))) _ h = ⊥-elim h
  same (suc (suc (suc x))) y                   h _ = ⊥-elim h

two-needed : way (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 ≡ none
two-needed = refl

three-branches : way (y-differs 1 ∷ []) 3 ≡ none
three-branches = refl
