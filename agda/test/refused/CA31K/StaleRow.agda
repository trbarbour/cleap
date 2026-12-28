{-# OPTIONS --safe --cubical-compatible #-}

-- After its last release an identity has no row. Before it, one reference with three places is left.
-- expect: UnequalTerms
-- because: nothing != just (0 , 3) of type Maybe (Nat × Nat)
module CA31K.StaleRow where

open import Kics.Base
open import CA29I.Controls using (six)
open import CA31K.Controls using (found-behind)
open import CA31K.Table

accepted : found-behind keep-all 3 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ release 0 ∷ []) 0 ≡ just (0 , 3)
accepted = refl

refused : found-behind keep-all 3 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ release 0 ∷ release 1 ∷ []) 0 ≡ just (0 , 3)
refused = refl
