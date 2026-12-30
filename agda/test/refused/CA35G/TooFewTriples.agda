{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that the shared forest's triples are enough for the best lower limit
-- expect: UnequalTerms
-- because: 3 != 4
module CA35G.TooFewTriples where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Controls using (turns ; worse-terms ; worse-blocks)
open import CA35G.Exact using (size)
open import CA35G.Refining

after-so-many : Nat → Nat
after-so-many g = lowest (now (rows (refine (mass-of one-or-other turns) g (begun one-or-other turns))))

accepted : after-so-many 4 ≡ 4
accepted = refl

refused-one : after-so-many 3 ≡ 4
refused-one = refl
