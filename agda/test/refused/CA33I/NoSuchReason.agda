{-# OPTIONS --safe --cubical-compatible #-}

-- What is wrong with a whole text can't be a missing place: the type of the reasons has no such case.
-- expect: UnequalTerms
-- because: Refusal !=< Unfit
module CA33I.NoSuchReason where

open import Kics.Base
open import CA32I.Saved using (Refusal ; no-such-place)
open import CA33I.Together

accepted : Unfit
accepted = other-plan

refused : Unfit
refused = no-such-place
