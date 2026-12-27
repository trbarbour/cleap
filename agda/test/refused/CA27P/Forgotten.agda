{-# OPTIONS --safe --cubical-compatible #-}

-- Two blocks that differ only in a key that isn't requested share their rows, if the split's bit is forgotten. The check can't say that they are apart. One block alone is apart.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA27P.Forgotten where

open import Kics.Base
open import CA27P.Apart using (checked)
open import CA27P.Controls

accepted : is-shared (checked 1 (([] , 1) ∷ [])) ≡ false
accepted = refl

refused : is-shared (checked 1 forgetful) ≡ false
refused = refl
