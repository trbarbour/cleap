{-# OPTIONS --safe --cubical-compatible #-}

-- The quotas of a history added up, in place of the transitions that it made. A replay
-- within them goes past the place where the client was, and finds an answer more.
-- expect: UnequalTerms
-- because: 1 ∷ [] != []
module CA20I.AddedQuotas where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA19J.Controls using (patient)
open import CA19J.Marks
open import CA19J.Runs using (quotas)
open import CA20I.Counting

opaque
  unfolding more more-counted

  accepted : fst (replay-all {t = deep} (from-limit 1 after 1 having-spent transitions (serve-counted patient (by-rounds 1 deep))))
             ≡ answers-given (serve-counted patient (by-rounds 1 deep))
  accepted = refl

  refused : fst (replay-all {t = deep} (from-limit 1 after 1 having-spent quotas patient))
            ≡ answers-given (serve-counted patient (by-rounds 1 deep))
  refused = refl
