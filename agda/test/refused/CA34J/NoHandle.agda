{-# OPTIONS --safe --cubical-compatible #-}

-- An act that is sent without a handle
-- expect: UnequalTerms
-- because: Act !=< Command
module CA34J.NoHandle where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA34J.Owner

open Owners book

accepted : Handle → Client
accepted h = send (command h (units 1)) λ _ → enough

refused-one : Handle → Client
refused-one h = send (units 1) λ _ → enough
