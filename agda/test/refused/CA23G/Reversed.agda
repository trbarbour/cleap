{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G: the cursor starts with `true` at an open unknown. The order is then the
-- reverse of the search's.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA23G.Reversed where

open import Kics.Base
open import CA13H.Store using (start)
open import CA13H.Enumerate using (listed)
open import CA23G.Cursor
open import CA23G.Controls using (last-in)

accepted : first-in 2 (start 2) ∷ [] ≡ firsts 1 (listed 2 (start 2))
accepted = refl

wrong : last-in 2 (start 2) ∷ [] ≡ firsts 1 (listed 2 (start 2))
wrong = refl
