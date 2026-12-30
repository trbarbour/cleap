{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H: only the pairs are answered. The one triple that shares nothing isn't known, so there is no number yet.
-- expect: UnequalTerms
-- because: !=
module CA36H.TooEarly where

open import Kics.Base
open import CA30R.Spend using (triple)
open import CA32P.Escape using (six-pairs ; p₁ ; p₂ ; p₃)
open import CA35D.Controls using (triangle)
open import CA36H.Carried
open import CA36H.Controls

accepted : followed-by triangle ((six-pairs ++ (triple p₁ p₂ p₃ ∷ []) , glance) ∷ []) ≡ counted 4
accepted = refl

refused : followed-by triangle ((six-pairs , glance) ∷ []) ≡ counted 4
refused = refl
