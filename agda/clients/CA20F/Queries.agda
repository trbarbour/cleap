{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: a query whose draw `w` the guard doesn't use, but the answer does. In
-- CA19F's `wider` nothing uses it, so its tree doesn't have the keys at all.
module CA20F.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA19F.Queries using (R-free)

carried : Nat → Nat → Nat → Nat → Pair
carried t u b c = bind x ⇐ upTo b inn (bind w ⇐ upTo u inn (bind y ⇐ upTo c inn settled (minus t (x + (y + y))) (pair x w)))

unquoteDecl carriedᴸ carriedᴱ R-carried = certify R-free (quote carried) carriedᴸ carriedᴱ R-carried
unquoteDecl carried-offer = hand-over R-carried (quote carried) carried-offer
