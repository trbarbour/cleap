{-# OPTIONS --safe --cubical-compatible #-}

-- A record with four entries is said to be finished with room for three.
-- expect: UnequalTerms
-- because: 3 != 4 of type Nat
module CA26N.OverTheRoom where

open import Kics.Base
open import Kics.Runtime
open import CA26N.Controls
open import CA26N.Scoped

accepted : priced-pairs 4 4 [] five-six wide ≡ (outcome ((5 , 5) ∷ (5 , 6) ∷ (6 , 7) ∷ (6 , 8) ∷ []) exhausted , 4)
accepted = refl

refused : Limited-pairs.in-scope-cost 3 4 [] one-two wide ≡ 4
refused = refl
