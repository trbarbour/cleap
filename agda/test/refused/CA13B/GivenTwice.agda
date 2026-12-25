{-# OPTIONS --safe --cubical-compatible #-}

-- A release takes the answers out. Left in the state, they are given again.
-- expect: UnequalTerms
-- because: 7 ∷ [] != []
module CA13B.GivenTwice where

open import Kics.Base
open import CA11F.Controls using (sevens)
open import CA13B.Machine
open import CA13B.Controls

accepted : so-far (snd (collect (resume 2 (root 1 sevens)))) ≡ []
accepted = refl

refused : so-far (snd (copy-out (resume 2 (root 1 sevens)))) ≡ []
refused = refl
