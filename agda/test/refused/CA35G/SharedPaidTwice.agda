{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a triple which several forests ask for stands in the agenda for each of them
-- expect: UnequalTerms
-- because: 4 != 9
module CA35G.SharedPaidTwice where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Controls using (turns ; worse-terms ; worse-blocks)
open import CA35G.Exact using (size)
open import CA35G.Refining

asked : Nat
asked = size (ahead (begun one-or-other turns))

accepted : asked ≡ 4
accepted = refl

refused-one : asked ≡ 9
refused-one = refl
