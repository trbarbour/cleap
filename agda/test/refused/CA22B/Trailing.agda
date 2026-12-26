{-# OPTIONS --safe --cubical-compatible #-}

-- One more digit after the last number. The faulty decoder of CA22B.Controls takes the
-- text, since it reads only what it needs.
-- expect: UnequalTerms
-- because: nothing != just (mark 1 1 (up-to 3) 9 7)
module CA22B.Trailing where

open import Kics.Base
open import CA22B.Text
open import CA22B.Header
open import CA22B.Controls using (lenient)

accepted : lenient (save (up-to 3) 9 7 ++ (d0 ∷ [])) ≡ just (mark 1 1 (up-to 3) 9 7)
accepted = refl

refused-place : decode (save (up-to 3) 9 7 ++ (d0 ∷ [])) ≡ just (mark 1 1 (up-to 3) 9 7)
refused-place = refl
