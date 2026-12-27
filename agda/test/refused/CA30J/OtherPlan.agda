{-# OPTIONS --safe --cubical-compatible #-}

-- The reply of one plan can't be saved as another plan's, though both stand at 0 to 8.
-- expect: UnequalTerms
-- because: != CA19B.Plan.Plan.block 0 tt [] (λ _ → 1) of type
module CA30J.OtherPlan where

open import Kics.Base
open import CA30J.Controls
open import CA30J.Tied

accepted : Saved eight-of-deep
accepted = more 3 (begin eight-of-deep 0)

refused : Saved eight-of-all
refused = more 3 (begin eight-of-deep 0)
