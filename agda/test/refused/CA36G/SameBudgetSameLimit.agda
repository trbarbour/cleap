{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that both agendas have the same lower limit after the same number of triples
-- expect: UnequalTerms
-- because: 2 != 3
module CA36G.SameBudgetSameLimit where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Exact using (size)
open import CA35G.Refining
open import CA36G.Controls using (last-one)
open import CA36G.Sparse

after-so-many : State 5 → Nat → Nat
after-so-many S g = lowest (now (rows (refine (mass-of one-or-other last-one) g S)))

accepted : after-so-many (begun one-or-other last-one) 2 ≡ after-so-many (started one-or-other last-one) 1
accepted = refl

refused-one : after-so-many (begun one-or-other last-one) 1 ≡ after-so-many (started one-or-other last-one) 1
refused-one = refl
