{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a term's own forest replaces the shared one's lower limit, also where it is worse
-- expect: UnequalTerms
-- because: 10 != 9
module CA35G.WorseReplaces where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Controls using (turns ; worse-terms ; worse-blocks)
open import CA35G.Exact using (size)
open import CA35G.Refining

at-the-end : Nat
at-the-end = lowest (now (rows (refine (mass-of worse-terms worse-blocks) 14 (begun worse-terms worse-blocks))))

accepted : at-the-end ≡ 10
accepted = refl

refused-one : at-the-end ≡ 9
refused-one = refl
