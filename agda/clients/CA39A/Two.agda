{-# OPTIONS --safe --cubical-compatible #-}

-- Compare expressibility, without choosing between tied routes.
module CA39A.Two where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime using (_≤_)
open import CA35B.Language
open import CA38B.Choose using (Guarded-by-two)
open import CA39A.Count
open import CA39A.Minimum

Two : Condition → Nat → Set
Two H b = Σ Nat λ u → Σ Nat λ v → Σ Nat λ w → Σ Nat λ z → Guarded-by-two H b u v w z

necessary : (H : Condition) (b : Nat) → Two H b → len (guards (minimum H b)) ≤ 2
necessary H b (u , v , w , z , M , (f , d , fit) , h) =
  least (minimum H b) M f d fit ((u , v) ∷ (w , z) ∷ []) h

-- Pad a shorter list at (0,1), outside every observed triangle.
pad : (b : Nat) (M : Condition) → On b (cut (0 , 1) M) M
pad b M zero zero l r with M 0 0
... | true = refl
... | false = refl
pad b M (suc x) y l r with M (suc x) y
... | true = refl
... | false = refl

sufficient : (H : Condition) (b : Nat) → len (guards (minimum H b)) ≤ 2 → Two H b
sufficient H b = go (guards a) (correct a)
  where
  a = minimum H b
  M = superset a
  t = names a
  draws : Σ _ λ f → Σ _ λ d → Fits M b f d
  draws = about-x (list t) b , about-y (list t) , exact t
  go : (gs : Guards) → On b (apply gs M) H → len gs ≤ 2 → Two H b
  go [] h l = 0 , 1 , 0 , 1 , M , draws , λ x y r s →
    trans (pad b (cut (0 , 1) M) x y r s) (trans (pad b M x y r s) (h x y r s))
  go ((u , v) ∷ []) h l = u , v , 0 , 1 , M , draws , λ x y r s →
    trans (pad b (cut (u , v) M) x y r s) (h x y r s)
  go ((u , v) ∷ (w , z) ∷ []) h l = u , v , w , z , M , draws , h
  go (_ ∷ _ ∷ _ ∷ _) h ()
