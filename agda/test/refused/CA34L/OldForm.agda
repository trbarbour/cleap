{-# OPTIONS --safe --cubical-compatible #-}

-- A lookup has replaced the version. With the form for the new index nothing goes. With the form from before, a place goes that session 0 still needs.
-- expect: UnequalTerms
-- because: 4 != 5 of type Nat
module CA34L.OldForm where

open import Kics.Base
open import CA34L.Controls using (left-if ; far ; new-form ; old-form)

accepted : left-if far new-form (false ∷ []) ≡ 5
accepted = refl

refused : left-if far old-form (false ∷ []) ≡ 5
refused = refl
