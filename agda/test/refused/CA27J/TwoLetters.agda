{-# OPTIONS --safe --cubical-compatible #-}

-- No search is over after two transitions: the first is a choice then, and two subtrees
-- outlast one more.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA27J.TwoLetters where

open import Kics.Base
open import CA27J.Controls using (s; y)
open import CA27J.Words

accepted : Whole (s ∷ y ∷ s ∷ [])
accepted = tt , tt

refused : Whole (s ∷ y ∷ [])
refused = tt , tt
