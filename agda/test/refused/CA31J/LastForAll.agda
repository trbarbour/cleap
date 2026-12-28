{-# OPTIONS --safe --cubical-compatible #-}

-- The last verdict for a demand on the way. After one unit the question is still open.
-- expect: UnequalTerms
-- because: reached != between (4 to 8) of type
module CA31J.LastForAll where

open import Kics.Base
open import CA23F.Interval using (_to_)
open import CA29J.Ask using (between ; reached)
open import CA29J.Controls using (Shown ; shown)
open import CA31J.Batch
open import CA31J.Controls

first : List Shown × Shown → Maybe Shown
first ([] , _)    = nothing
first (r ∷ _ , _) = just r

accepted : just (shown (between (4 to 8)) 0 (4 to 8)) ≡ first (all-shown short (1 ∷ 5 ∷ []))
accepted = refl

refused : just (shown reached 0 (4 to 8)) ≡ first (all-shown short (1 ∷ 5 ∷ []))
refused = refl
