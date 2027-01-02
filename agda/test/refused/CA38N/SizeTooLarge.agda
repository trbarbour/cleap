{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N: the size in front of a plan is too large. The codec reads the plan, and the spelling is right, but this isn't the plan's text.
-- expect: UnequalTerms
-- because: nothing != just nobody
module CA38N.SizeTooLarge where

open import Kics.Base
open import CA22B.Text using (write)
open import CA38N.Controls using (module Plans ; nobody)

accepted : Plans.decode-faster (write (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ just nobody
accepted = refl

refused : Plans.decode-faster (write (3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ just nobody
refused = refl
