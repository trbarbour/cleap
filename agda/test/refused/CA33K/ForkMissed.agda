{-# OPTIONS --safe --cubical-compatible #-}

-- Session 3 was forked from 2, which was forked from 0. If it joins a family of session 2, an index for the family misses it.
-- expect: UnequalTerms
-- because: nothing != just 0 of type Maybe Nat
module CA33K.ForkMissed where

open import Kics.Base
open import CA33K.Controls using (handed-by ; by-family-name ; by-forked-from)

accepted : handed-by by-family-name ≡ just 0 ∷ just 0 ∷ just 0 ∷ []
accepted = refl

refused : handed-by by-forked-from ≡ just 0 ∷ just 0 ∷ just 0 ∷ []
refused = refl
