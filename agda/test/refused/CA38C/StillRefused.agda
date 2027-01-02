{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: the request that needs three answers is said to have no outcome, as in CA37C.
-- expect: UnequalTerms
-- because: of type Maybe
module CA38C.StillRefused where

open import Kics.Base
open import CA35C.Asked
import CA37C.Decide as Two
open import CA38C.Decide

accepted : Two.ask-without [] [] third 0 1 3 9 ≡ nothing
accepted = refl

refused : ask-without [] [] third 0 1 3 9 ≡ nothing
refused = refl
