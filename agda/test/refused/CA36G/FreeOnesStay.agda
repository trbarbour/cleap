{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that the sparse agenda is as long as CA35G's
-- expect: UnequalTerms
-- because: 3 != 8
module CA36G.FreeOnesStay where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Exact using (size)
open import CA35G.Refining
open import CA36G.Controls using (last-one)
open import CA36G.Sparse

asked : Nat
asked = size (ahead (started one-or-other last-one))

accepted : asked ≡ 3
accepted = refl

refused-one : asked ≡ 8
refused-one = refl
