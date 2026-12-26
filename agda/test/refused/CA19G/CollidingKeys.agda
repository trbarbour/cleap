{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G: an index that looks at a part of a key finds the unknown of another one. So
-- it can't be shown to find what the list finds.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA19G.CollidingKeys where

open import Kics.Base
open import CA18B.Hints using (key; unknown-of)
open import CA18B.Payment using (keys-of)
open import CA19G.Index
open import CA19G.Controls

accepted : lookup (keys-of 4 2) (index (keys-of 4 2) λ x → x) (key (keys-of 4 2) (inr (inr (inl tt)))) ≡ unknown-of (keys-of 4 2) (key (keys-of 4 2) (inr (inr (inl tt))))
accepted = refl

wrong : lookup (keys-of 4 2) (colliding (keys-of 4 2)) (shortened (key (keys-of 4 2) (inr (inr (inl tt))))) ≡ unknown-of (keys-of 4 2) (key (keys-of 4 2) (inr (inr (inl tt))))
wrong = refl
