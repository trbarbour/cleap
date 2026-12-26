{-# OPTIONS --safe --cubical-compatible #-}

-- The second page is read for a caller that raised its limit by more.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA19L.OtherStep where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : latest (serve-both 9 two-rounds 1 two) ≡ latest (resume 9 (raise 1 (resume 9 (start 1 two t))))
accepted = refl

refused : latest (restored (onto (given-by (page (begun two-rounds))) []) two (page₂ two-rounds)) ≡ latest (resume 9 (raise 1 (resume 9 (start 1 two t))))
refused = refl
