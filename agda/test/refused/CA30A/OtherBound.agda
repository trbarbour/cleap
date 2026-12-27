{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A: the evidence names another bound than the argument has.
-- expect: UnequalTerms
-- because: Kics.Types.Natᴸ.zeroᴸ !=
module CA30A.OtherBound where

open import Kics.Base
open import CA19F.Certified
open import CA30A.Caller

accepted : Chain-offer stamps-offer [] (arguments 3 1 1 1)
accepted = an-upTo _ 1 refl , an-upTo _ 1 refl , an-upTo _ 1 refl , tt

refused : Chain-offer stamps-offer [] (arguments 3 1 1 1)
refused = an-upTo _ 1 refl , an-upTo _ 2 refl , an-upTo _ 1 refl , tt
