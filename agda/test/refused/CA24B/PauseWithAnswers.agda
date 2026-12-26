{-# OPTIONS --safe --cubical-compatible #-}

-- A pause of this check with the answers so far. There is no place for them.
-- expect: UnequalTerms
-- because: (Σ (List Nat) (λ _ → Sessionᶜ Nat)) !=< (Sessionᶜ Nat)
module CA24B.PauseWithAnswers where

open import Kics.Base
open import CA11J.RoundsStores
open import CA12A.Controls using (deep)
open import CA24B.Checking

accepted : Verified compressed 1 deep 4
accepted = pending 0 (sessionᶜ [] [])

so-far : List Nat × Sessionᶜ Nat
so-far = (2 ∷ []) , sessionᶜ [] []

refused : Verified compressed 1 deep 4
refused = pending 0 so-far
