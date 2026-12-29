{-# OPTIONS --safe --cubical-compatible #-}

-- A demand behind the closing of a session. No history has one.
-- expect: CannotApply
-- because: does not have function type
module CA33J.BehindClose where

open import Kics.Base
open import CA33J.Session

accepted : History
accepted = units 1 close

refused : History
refused = close (units 1 so-far)
