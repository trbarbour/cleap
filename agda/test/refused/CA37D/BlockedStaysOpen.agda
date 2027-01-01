{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D: the region that went on is settled, the one in which four share too much isn't.
-- expect: UnequalTerms
-- because: 7 != 8 of type Nat
module CA37D.BlockedStaysOpen where

open import Kics.Base
open import CA30R.Ledger using (Limits ; from-to ; lowest)
open import CA37D.Controls
open import CA37D.Turns using (in-rotation)

lows : List (List Nat × (Limits × Nat)) → List Nat
lows []                 = []
lows ((_ , k , _) ∷ gs) = lowest k ∷ lows gs

accepted : lows (Seen.each-one (Ten.after in-rotation 9)) ≡ 8 ∷ 7 ∷ []
accepted = refl

refused : lows (Seen.each-one (Ten.after in-rotation 9)) ≡ 8 ∷ 8 ∷ []
refused = refl
