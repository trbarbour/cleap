{-# OPTIONS --safe --cubical-compatible #-}

-- After limit 1 two choices wait. With the threshold 2 this isn't too many, so the next round doesn't begin at the root.
-- expect: UnequalTerms
-- because: false != true
module CA17C.AboveNotEqual where

open import Kics.Base
open import CA17C.Switch
open import CA17C.Controls

accepted : at-root 1 3 (start itself [] 0 full) ≡ false ∷ false ∷ true ∷ []
accepted = refl

refused : at-root 2 3 (start itself [] 0 full) ≡ false ∷ false ∷ true ∷ []
refused = refl
