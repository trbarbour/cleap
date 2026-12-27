{-# OPTIONS --safe --cubical-compatible #-}

-- The inner record needs four visits, three are left, and it's said to be made.
-- expect: UnequalTerms
-- because: != made 2 4 of type Event ⊥
module CA29M.OneVisitShort where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Controls using (in-each-other ; second)
open import CA29M.Controls
open import CA29M.Scoped
open import CA29M.Tally

accepted : notes (of 5 14) ≡ has-keys 5 ∷ made 3 5 ∷ made 2 4 ∷ released 2 ∷ released 3 ∷ []
accepted = refl

refused : notes (of 5 13) ≡ has-keys 5 ∷ made 3 5 ∷ made 2 4 ∷ released 2 ∷ released 3 ∷ []
refused = refl
