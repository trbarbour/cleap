{-# OPTIONS --safe --cubical-compatible #-}

-- What is opened with more left to spend isn't like what the list version opens.
-- expect: UnequalTerms
-- because: 1 != 0
module CA17D.OtherPrice where

open import Kics.Base
open import Kics.Runtime
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine as L using (module Keep)
open import CA17D.Machine
open import CA17D.Same

module _ (ws : List (Waiting Nat)) (us : List (L.Waiting Nat)) (w : ws ∼ʷ us) where

  accepted : opened 1 ws [] ∼ Keep.opened 1 us []
  accepted = opened-alike 1 ws us w [] [] tt

  refused : opened 1 ws [] ∼ Keep.opened 0 us []
  refused = opened-alike 1 ws us w [] [] tt
