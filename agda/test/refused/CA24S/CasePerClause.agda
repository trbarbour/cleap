{-# OPTIONS --safe --cubical-compatible #-}

-- Two clauses on one name need two cases, whatever the signs are.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA24S.CasePerClause where

open import Kics.Base
open import CA23I.Controls using (one-bit ; x-or-y ; x-or-not-y ; not-x-or-y ; z-or-not-y ; xz-are ; chosen)
open import CA24S.Controls

accepted : fst (case-numbers (one-bit (x-or-y ∷ z-or-not-y ∷ []))) ≡ 4
accepted = refl

refused : fst (case-numbers (one-bit (x-or-y ∷ not-x-or-y ∷ []))) ≡ 4
refused = refl
