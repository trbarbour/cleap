{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S: the queue of the region that was asked isn't kept after the answer. The other one is.
-- expect: UnequalTerms
-- because: 8 != 3 of type Nat
module CA37S.KeptTooLong where

open import Kics.Base
open import CA30R.Ledger using (Limits ; from-to ; lowest)
open import CA30R.Spend using (pair)
open import CA37S.Controls
open Marked

lows : List (List Nat × Limits) → List Nat
lows []             = []
lows ((_ , k) ∷ ks) = lowest k ∷ lows ks

accepted : lows (limits-after (pair (inr (inr (inl tt))) (inr (inr (inr (inl tt))))) marked) ≡ 1 ∷ 8 ∷ []
accepted = refl

refused : lows (limits-after (pair (inr (inr (inl tt))) (inr (inr (inr (inl tt))))) marked) ≡ 1 ∷ 3 ∷ []
refused = refl
