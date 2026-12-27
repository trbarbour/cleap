{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q: a key that was decided already is decided again, for the other side. What was taken stays.
-- expect: UnequalTerms
-- because: of type List (Nat × Nat)
module CA29Q.OtherSide where

open import Kics.Base
open import Kics.Runtime
open import CA19F.Queries using (change-offer)
open import CA27B.Controls using (three; x₀)
open import CA29Q.Controls using (at-first)
open import CA29Q.Proposal

accepted : search 9 [] (taken-tree (at-first true) (taken-tree [] (tree change-offer [] (three 1 2 1)))) ≡ search 9 ((x₀ , true) ∷ []) (tree change-offer [] (three 1 2 1))
accepted = refl

refused : search 9 [] (taken-tree (at-first true) (taken-tree (at-first false) (tree change-offer [] (three 1 2 1)))) ≡ search 9 ((x₀ , true) ∷ (x₀ , false) ∷ []) (tree change-offer [] (three 1 2 1))
refused = refl
