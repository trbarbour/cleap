{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D: after a split a part has paid for its own members only, and not all that its region had paid.
-- expect: UnequalTerms
-- because: 1 != 5 of type Nat
module CA37D.NotPaidByEach where

open import Kics.Base
open import CA30R.Ledger using (Limits)
open import CA37D.Controls
open import CA37D.Turns using (in-rotation)

shares : List (List Nat × (Limits × Nat)) → List Nat
shares []                 = []
shares ((_ , _ , p) ∷ gs) = p ∷ shares gs

accepted : shares (Seen.each-one (Four.after in-rotation 5)) ≡ 1 ∷ 4 ∷ []
accepted = refl

refused : shares (Seen.each-one (Four.after in-rotation 5)) ≡ 5 ∷ 4 ∷ []
refused = refl
