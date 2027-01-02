{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38A: two targets with the same bounds, and the rule is said to pick the same search.
-- expect: UnequalTerms
-- because: of type Strategy
module CA38A.TargetIgnored where

open import Kics.Base
open import CA37Q.Caller
open import CA38A.Rule

accepted : aimed 2 7 2 ≡ aimed 2 5 2
accepted = refl

refused : aimed 2 7 2 ≡ aimed 2 13 2
refused = refl
