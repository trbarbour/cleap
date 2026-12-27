{-# OPTIONS --safe --cubical-compatible #-}

-- For L = 7 and k = 1 there are 8 places, so two probes aren't enough. Three are.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA27T.TwoProbes where

open import Kics.Base
open import CA27T.Exact

accepted : Enough {Nat} 0 7 3
accepted = enough 0 7 3 tt

refused : Enough {Nat} 0 7 2
refused = enough 0 7 2 tt
