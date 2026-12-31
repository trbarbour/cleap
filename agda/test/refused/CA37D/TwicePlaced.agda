{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D: a list with a member twice isn't a region. Its second place isn't found again from the member, so a question about it would be worth something in one ledger only.
-- expect: UnequalTerms
-- because: inl tt != inr (inl x)
module CA37D.TwicePlaced where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA36D.Regions using (as-family)
open import CA37D.Own using (Distinct)

accepted : Distinct {2} (as-family (inl tt ∷ inr (inl tt) ∷ []))
accepted (inl _)       = refl
accepted (inr (inl _)) = refl

refused : Distinct {2} (as-family (inl tt ∷ inl tt ∷ []))
refused (inl _)       = refl
refused (inr (inl _)) = refl
