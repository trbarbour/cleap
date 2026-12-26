{-# OPTIONS --safe --cubical-compatible #-}

-- One open split over two leaves is one stopped prefix, not two.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA20D.PerBranch where

open import Kics.Base
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.Controls

accepted : length (waiting (from-start 0 pair)) ≡ 1
accepted = refl

refused : length (waiting (from-start 0 pair)) ≡ length (stopped 0 [] pair)
refused = refl
