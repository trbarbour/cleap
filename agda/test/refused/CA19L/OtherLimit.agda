{-# OPTIONS --safe --cubical-compatible #-}

-- The record is read for a caller with a larger limit. The questions are answered alike.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA19L.OtherLimit where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : latest (restored [] three (page (keep t 2 two))) ≡ latest (resume 20 (start 2 three t))
accepted = refl

refused : latest (restored [] three (page (keep t 2 two))) ≡ latest (resume 20 (start 3 three t))
refused = refl
