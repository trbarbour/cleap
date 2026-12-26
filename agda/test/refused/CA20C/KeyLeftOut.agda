{-# OPTIONS --safe --cubical-compatible #-}

-- The word of a request must name every key that the plan can draw. Here it doesn't name the last one.
-- expect: UnequalTerms
-- because: CA18D.Word.key-at 2 (x , y , tt) (inr (inl tt)) ≡
module CA20C.KeyLeftOut where

open import Kics.Base
open import CA20C.Partition using (Asks-only)
open import CA20C.Controls

accepted : Asks-only 3 xyz [] three
accepted = three-asks

refused : Asks-only 2 (x , y , tt) [] three
refused = inl (inl tt , refl) , (λ { (inl _) → inl (inr (inl tt) , refl) }) , λ { (inl _) → inl (inr (inl tt) , refl) }
