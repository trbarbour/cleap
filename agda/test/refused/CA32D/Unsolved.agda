{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D: the last block shares three different tuples with three others. While one of the
-- three triples isn't solved, two of them might be the same tuple, and the limit is 6, not 5.
-- expect: UnequalTerms
-- because: 6 != 5 of type Nat
module CA32D.Unsolved where

open import Kics.Base
open import CA32D.Controls using (outside ; answered ; all-known ; pairs-known ; uppers)
open import CA30R.Spend using (triple)

accepted : fst (snd (uppers outside (all-known outside))) ≡ 5
accepted = refl

refused : fst (snd (uppers outside (answered outside (triple (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inl tt) ∷ triple (inr (inr (inr (inl tt)))) (inr (inl tt)) (inl tt) ∷ []) (pairs-known outside)))) ≡ 5
refused = refl
