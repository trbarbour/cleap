{-# OPTIONS --safe --cubical-compatible #-}

-- Three visits find the key and three make the record. With five the last one isn't paid.
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA28M.OneVisitShort where

open import Kics.Base
open import CA25P.Controls using (one-two ; five-six)
open import CA28M.Client
open import CA28M.Controls

accepted : total (paying 6 3 one-two five-six) ≡ 6
accepted = refl

refused : total (paying 5 3 one-two five-six) ≡ 6
refused = refl
