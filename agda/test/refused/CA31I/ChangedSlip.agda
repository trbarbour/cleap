{-# OPTIONS --safe --cubical-compatible #-}

-- The same as data: the slip is compared with the request, and there is no place.
-- expect: UnequalTerms
-- because: nothing != just
module CA31I.ChangedSlip where

open import Kics.Base
open import CA29C.Controls using (two)
open import CA31I.Controls
open import CA31I.Place

accepted : admit 5 [] wide after-one ≡ just (place [] (true ∷ false ∷ []))
accepted = refl

refused : admit 5 ((two , true) ∷ []) wide after-one ≡ just (place [] (true ∷ false ∷ []))
refused = refl
