{-# OPTIONS --safe --cubical-compatible #-}

-- The one answer is on the last of four tails, and it has that tail's number. A search that restarts must still go through all four.
-- expect: UnequalTerms
-- because: 3 != 0
module CA18G.FirstTailOnly where

open import Kics.Base
open import Kics.Runtime
open import CA18G.Controls

accepted : labelled 3 last-tail ≡ silent 6 (outcome (3 ∷ []) exhausted ∷ [])
accepted = refl

refused : labelled 3 last-tail ≡ silent 6 (outcome (0 ∷ []) exhausted ∷ [])
refused = refl
