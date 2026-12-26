{-# OPTIONS --safe --cubical-compatible #-}

-- Without its decisions the halted end asks again for a key of its own route.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA21H.Forgotten where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA19B.Words using (stopped)
open import CA21H.Refine
open import CA21H.Controls

accepted : status (outcome-of-ends (refine 1 (rich 1 [] asks-again))) ≡ exhausted
accepted = refl

refused : status (outcome-of-ends (each (rich 1 [] asks-again) (forgetful 1))) ≡ exhausted
refused = refl
