{-# OPTIONS --safe --cubical-compatible #-}

-- CA17B's search, sent on from the present search's number for the same history. It counts
-- the beginning of a round otherwise, so the first 7 comes again.
-- expect: UnequalTerms
-- because: 7 ∷ [] != []
module CA21C.OldNumber where

open import Kics.Base
open import CA11J.RoundsStoresCertified
open import CA17A.Controls using (pairs)
open import CA20K.Controls using (paced)
open import CA21C.Compatible
open import CA21C.Controls

opaque
  unfolding more-alike

  accepted : goes-on-from (paced 1 pairs) (page 7) (of 2) ≡ goes-on-from (paced 1 pairs) (of 1) (of 2)
  accepted = refl

  refused : goes-on-from (paced 1 pairs) (page 5) (of 2) ≡ goes-on-from (paced 1 pairs) (of 1) (of 2)
  refused = refl
