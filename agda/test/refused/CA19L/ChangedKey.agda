{-# OPTIONS --safe --cubical-compatible #-}

-- The record is read for a caller that has decided a key which was open.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA19L.ChangedKey where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : latest (serve 9 (record-one 2) changed) ≡ latest (resume 9 (start 2 changed t))
accepted = refl

refused : latest (restored [] changed (page (record-one 2))) ≡ latest (resume 9 (start 2 changed t))
refused = refl
