{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H: only the pairs are answered. The one triple that shares nothing isn't known, so there is no number yet.
-- expect: UnequalTerms
-- because: nothing != just 4
module CA36H.TooEarly where

open import Kics.Base
open import CA30R.Spend using (triple)
open import CA32P.Escape using (six-pairs ; p₁ ; p₂ ; p₃)
open import CA35D.Controls using (triangle)
open import CA36H.Carried
open import CA36H.Controls

accepted : number-of (followed-by triangle ((six-pairs ++ (triple p₁ p₂ p₃ ∷ []) , glance) ∷ [])) ≡ just 4
accepted = refl

refused : number-of (followed-by triangle ((six-pairs , glance) ∷ [])) ≡ just 4
refused = refl
