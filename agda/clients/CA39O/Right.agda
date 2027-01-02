{-# OPTIONS --safe --cubical-compatible #-}

module CA39O.Right where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import CA38O.Check
open import CA39O.Stream

append : (d : Nat) (q : Cursor) (xs ys : List Nat) →
         feed d (feed d q xs) ys ≡ feed d q (xs ++ ys)
append d draining xs ys = refl
append d (live l s) [] ys = refl
append d (live zero s) (_ ∷ _) ys = refl
append d (live (suc l) s) (c ∷ cs) ys with known d (step d s c)
... | true = append d (live l (step d s c)) cs ys
... | false = append d (live l (step d s c)) cs ys

whole : (d l : Nat) (s : State) (cs : List Nat) →
        finish d (feed d (live l s) cs) ≡ run d l s cs
whole d l s [] = refl
whole d zero s (_ ∷ _) = refl
whole d (suc l) s (c ∷ cs) with known d (step d s c)
... | true = whole d l (step d s c) cs
... | false = whole d l (step d s c) cs

-- The second component holds even after an overlong or malformed first frame.
framed : (l d : Nat) (xs ys : List Nat) →
         close l d (feed d (feed d (start l) xs) ys) ≡ (check l d (xs ++ ys) , start l)
framed l d xs ys = trans (cong (close l d) (append d (start l) xs ys))
  (cong (λ v → v , start l) (whole d l in-task (xs ++ ys)))
