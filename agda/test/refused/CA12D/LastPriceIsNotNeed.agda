{-# OPTIONS --safe --cubical-compatible #-}

-- Every solution of target 120 is returned at 121. The search is finished at b + c = 180 and not before.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12D.LastPriceIsNotNeed where

open import Kics.Base
open import Kics.Runtime
open import CA12D.Interval
open import CA12D.Replay

accepted : reference 120 120 60 180 ≡ outcome (interval 120 120 60) exhausted
accepted = all-returned 120 120 60 180 tt

refused : reference 120 120 60 121 ≡ outcome (interval 120 120 60) exhausted
refused = all-returned 120 120 60 121 tt
