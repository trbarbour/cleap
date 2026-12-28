{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A: the package's examples begin at the supply `[]`, and the guide's `ask` at `left []`.
-- The outcomes are equal, and the trees are not, since their choices have other names.
-- expect: UnequalTerms
-- because: [] != false ∷ []
module CA31A.OtherSupply where

open import Kics.Base
open import CA19F.Certified
open import CA31A.Same using (guide)
open import CA31A.Stock

accepted : (t b c : Nat) → tree joined-offer start (numbers t b c) ≡ guide joinedᴸ t b c
accepted t b c = refl

refused : (t b c : Nat) → tree joined-offer [] (numbers t b c) ≡ guide joinedᴸ t b c
refused t b c = refl
