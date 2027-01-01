{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S: a caller who looks for the first time after the third solve doesn't know what one knows who looked after the second one too.
-- expect: UnequalTerms
-- because: 7 != 8 of type Nat
module CA37S.LooksOnce where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37S.Controls

accepted : limits-of (Late.after (2 ∷ 1 ∷ [])) ≡ (from-to 8 8 , from-to 7 8)
accepted = refl

refused : limits-of (Late.after (3 ∷ [])) ≡ (from-to 8 8 , from-to 7 8)
refused = refl
