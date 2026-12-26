{-# OPTIONS --safe --cubical-compatible #-}

-- What a walk gives has no place for the answers that it passed.
-- expect: UnequalTerms
-- because: (Σ (List Nat) (λ _ → Session Nat)) !=< (Session Nat)
module CA25J.AnswersKept where

open import Kics.Base
open import CA11J.Rounds using (Session; session)
open import CA11J.RoundsStores using (list)
open import CA25J.Frugal using (Walked; came)

accepted : Session Nat → Walked list Nat
accepted x = came x

refused : List Nat × Session Nat → Walked list Nat
refused r = came r
