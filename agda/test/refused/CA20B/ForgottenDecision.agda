{-# OPTIONS --safe --cubical-compatible #-}

-- The decision of a split isn't carried to the block, where the same key is drawn again.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA20B.ForgottenDecision where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Project using (size)
open import CA19A.Compile using (added)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA19B.Words using (stopped)
open import CA20B.Shared
open import CA20B.Plans
open import CA20B.Controls

accepted : one-pass 2 [] again ≡ from-store 2 [] again
accepted = refl

refused : forgetful 2 [] again ≡ from-store 2 [] again
refused = refl
