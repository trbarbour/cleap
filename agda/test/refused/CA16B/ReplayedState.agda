{-# OPTIONS --safe --cubical-compatible #-}

-- The client takes the first 7 and goes on from the compressed state that still has it.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA16B.ReplayedState where

open import Kics.Base
open import CA13B.Machine
open import CA13C.Delivery using (go; take)
open import CA16B.Run
open import CA16B.Controls using (halfway)

accepted : fst (collect halfway) ++ delivered (go 1 ∷ take ∷ []) (emptied halfway) ≡ 7 ∷ 7 ∷ []
accepted = refl

refused : fst (collect halfway) ++ delivered (go 1 ∷ take ∷ []) halfway ≡ 7 ∷ 7 ∷ []
refused = refl
