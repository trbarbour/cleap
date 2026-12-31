{-# OPTIONS --safe --cubical-compatible #-}

-- The second process writes z first and refuses other layouts, so it isn't a step of a history.
-- `CA36T.Controls.history` has a second process that keeps the layout, and is accepted.
-- expect: UnequalTerms
-- because: != written-in plain
module CA36T.ChangedMiddle where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA35I.Bundles using (bundle)
open import CA36I.Envelope
open import CA36I.Program using (bundle-rows)
open import CA36T.Histories
open import CA36T.Controls using (strict; plain; at)

opaque
  unfolding more-counted more-countedᶜ from-list

  step : asked-of bundle-rows (bundle 1 4 1) 0 strict list 90 (seal plain (at 20)) (20 ∷ []) (0 answers-within 5 ∷ []) ≡ written-in plain _
  step = refl
