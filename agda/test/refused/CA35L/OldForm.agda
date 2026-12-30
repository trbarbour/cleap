{-# OPTIONS --safe --cubical-compatible #-}

-- A lookup has replaced the version. The way that was noted before is still right, and nothing goes. The old normal form frees a place that session 0 still needs.
-- expect: UnequalTerms
-- because: 4 != 5 of type Nat
module CA35L.OldForm where

open import Kics.Base
open import CA34L.Controls using (left-if ; near ; far)
open import CA34L.Tidy using (normal-in)
open import CA35L.Carry using (note-in)
open import CA35L.Controls using (index-in)

accepted : left-if far (index-in (λ s → note-in s (false ∷ true ∷ [])) near) (false ∷ []) ≡ 5
accepted = refl

refused : left-if far (index-in (λ s → normal-in s (false ∷ true ∷ [])) near) (false ∷ []) ≡ 5
refused = refl
