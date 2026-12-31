{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that the last triple of the sparse agenda isn't needed
-- expect: UnequalTerms
-- because: 3 != 4
module CA36G.LastLeftOut where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Exact using (size)
open import CA35G.Refining
open import CA36G.Controls using (last-one)
open import CA36G.Sparse

after-so-many : Nat → Nat
after-so-many g = lowest (now (rows (refine (mass-of one-or-other last-one) g (started one-or-other last-one))))

accepted : after-so-many 3 ≡ 4
accepted = refl

refused-one : after-so-many 2 ≡ 4
refused-one = refl
