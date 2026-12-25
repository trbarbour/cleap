{-# OPTIONS --safe --cubical-compatible #-}

-- The client takes the first 7 and goes on from the state that still has it.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA13C.ReplayedState where

open import Kics.Base
open import CA11F.Machine
open import CA13C.Delivery
open import CA13C.Controls using (halfway)

accepted : fst (collect halfway) ++ delivered (go 1 ∷ take ∷ []) (emptied halfway) ≡ 7 ∷ 7 ∷ []
accepted = refl

refused : fst (collect halfway) ++ delivered (go 1 ∷ take ∷ []) halfway ≡ 7 ∷ 7 ∷ []
refused = refl
