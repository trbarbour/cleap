{-# OPTIONS --safe --cubical-compatible #-}

-- Units that come after the end are used up. They are handed back.
-- expect: UnequalTerms
-- because: 3 != 5 of type Nat
module CA31J.UnitsKept where

open import Kics.Base
open import CA23F.Interval using (_to_)
open import CA29J.Ask using (reached)
open import CA29J.Controls using (shown)
open import CA31J.Batch
open import CA31J.Controls

accepted : shown reached 5 (7 to 7) ≡ snd (all-shown short (6 ∷ 2 ∷ []))
accepted = refl

refused : shown reached 3 (7 to 7) ≡ snd (all-shown short (6 ∷ 2 ∷ []))
refused = refl
