{-# OPTIONS --safe --cubical-compatible #-}

-- A pause of this check with the answers so far. There is no place for them.
-- expect: UnequalTerms
-- because: Σ (List Nat) (λ _ → Session Nat) !=< Session Nat
module CA23B.PauseWithAnswers where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA23B.Forgetful

accepted : Verified 1 deep 4
accepted = pending (0 left-at session [] [])

so-far : List Nat × Session Nat
so-far = (2 ∷ []) , session [] []

refused : Verified 1 deep 4
refused = pending (0 left-at so-far)
