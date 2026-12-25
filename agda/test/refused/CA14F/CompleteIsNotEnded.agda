{-# OPTIONS --safe --cubical-compatible #-}

-- All three payments are returned at fuel 5, and the search is still cut.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA14F.CompleteIsNotEnded where

open import Kics.Base
open import Kics.Runtime
open import CA12D.Replay

accepted : answers (reference 6 4 3 5) ≡ answers (reference 6 4 3 7)
accepted = refl

refused : status (reference 6 4 3 5) ≡ status (reference 6 4 3 7)
refused = refl
