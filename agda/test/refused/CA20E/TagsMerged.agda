{-# OPTIONS --safe --cubical-compatible #-}

-- Two answers with one value keep their own tags. The value does not join them into one entry.
-- expect: UnequalTerms
-- because: 4 != 8 of type Nat
module CA20E.TagsMerged where

open import Kics.Base
open import CA19D.Controls using (x-is ; ⟪_,_⟫ ; — ; F ; T)
open import CA20E.Controls

accepted : tags 1 (x-is true) same-twice ≡ (⟪ F , — ⟫ , 4) ∷ (⟪ T , — ⟫ , 4) ∷ []
accepted = refl

refused : tags 1 (x-is true) same-twice ≡ (⟪ F , — ⟫ , 8) ∷ []
refused = refl
