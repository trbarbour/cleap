{-# OPTIONS --safe --cubical-compatible #-}

-- A later release that takes texts from before as written with z first. They were written with the
-- sum first. `CA37I.Controls.there-and-back-again` has the honest neighbour.
-- expect: UnequalTerms
-- because: z-first != CA36I.Layouts.Order.sum-first
module CA37I.Dishonest where

open import Kics.Base
open import CA35I.Bundles using (bundle)
open import CA36I.Envelope
open import CA36I.Program using (bundle-rows)
open import CA37I.Releases
open import CA37I.Adapter using (old; new)

honest : Honest bundle-rows (bundle 1 4 1) 0 old record { now = new ; if-other = keep-theirs ; if-untagged = taken-as new }
honest = declares refl
