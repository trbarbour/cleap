{-# OPTIONS --safe --cubical-compatible #-}

-- The third process was allowed 19 transitions and needs 20. It gave no text, so it isn't a step of a
-- history. `CA36T.Controls.history` allows 20.
-- expect: UnequalTerms
-- because: nothing != just
module CA36T.NoText where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA35I.Bundles using (bundle)
open import CA35I.Whole using (text-in)
open import CA36I.Envelope
open import CA36I.Program using (bundle-rows)
open import CA36J.Stops using (went-on)
open import CA36T.Controls using (plain; at)

opaque
  unfolding more-counted more-countedᶜ from-list

  gives : seal-if plain (text-in (went-on (queries-of bundle-rows) (bundle 1 4 1) 0 list 90 (at 20) (19 ∷ []) (9 answers-within 99 ∷ []))) ≡ just (seal plain (at 40))
  gives = refl
