{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, a query whose path has to leave the usual one twice. All that `unquoteDecl`
-- introduces is generated.
module CA32Q.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA30B.Queries using (pick; R-spare-after)

-- Two draws. Each is read only if its own coin says 0, and the usual path has 1 for both. So
-- a path that meets all keys takes the other side twice.
two-hidden : Nat → Nat → Nat → Pair
two-hidden t b c = bind u ⇐ upTo b inn (bind x ⇐ coin inn (bind y ⇐ pick x u 0 inn (bind v ⇐ upTo c inn (bind z ⇐ fresh coin inn (bind w ⇐ pick z v 0 inn
  settled (minus t (y + w)) (pair y w))))))

unquoteDecl two-hiddenᴸ two-hiddenᴱ R-two-hidden = certify R-spare-after (quote two-hidden) two-hiddenᴸ two-hiddenᴱ R-two-hidden

unquoteDecl two-hidden-offer = hand-over R-two-hidden (quote two-hidden) two-hidden-offer

packed : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : _} → Offer e f → Bool
packed (checked _)  = true
packed (ordinary _) = false

has-package : packed two-hidden-offer ≡ true
has-package = refl
