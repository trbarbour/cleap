{-# OPTIONS --safe --cubical-compatible #-}

-- Agreement on a set of identities is no agreement on all of them.
-- expect: UnequalTerms
-- because: != nothing of type Maybe Bool
module CA9C.HiddenConflict where

open import Kics.Base
open import CA9C.Partial

module I = At []

control : Agree (restrict I.hides I.went-left) (restrict I.hides I.went-right)
control = I.hidden

wrong : Agree I.went-left I.went-right
wrong = I.hidden
