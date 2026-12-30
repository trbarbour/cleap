{-# OPTIONS --safe --cubical-compatible #-}

-- With more fuel a path draws a key that none drew before. That is another question: a way that was noted for the first one names the other side in it.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA35L.OtherQuestion where

open import Kics.Base
open import CA35L.Carry using (note-in)
open import CA35L.Controls using (with-fuel)

accepted : note-in (with-fuel 2) (note-in (with-fuel 2) (true ∷ [])) ≡ note-in (with-fuel 2) (true ∷ [])
accepted = refl

refused : note-in (with-fuel 2) (note-in (with-fuel 1) (true ∷ [])) ≡ note-in (with-fuel 2) (true ∷ [])
refused = refl
