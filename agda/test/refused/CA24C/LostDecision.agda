{-# OPTIONS --safe --cubical-compatible #-}

-- A trie that has lost a decision. One transition doesn't show it, and the second does.
-- expect: UnequalTerms
-- because: CA23C.Trace.Trace.ended != CA23C.Trace.Trace.going
module CA24C.LostDecision where

open import Kics.Base
open import CA11J.RoundsStores
open import CA24C.Observed
open import CA24C.Controls using (kept; lost)

opaque
  unfolding kept

  accepted : notes compressed 1 kept ≡ notes compressed 1 lost
  accepted = refl

  refused : notes compressed 2 kept ≡ notes compressed 2 lost
  refused = refl
