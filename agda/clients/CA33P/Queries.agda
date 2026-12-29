{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P, a query whose path has to leave the usual one three times. All that
-- `unquoteDecl` introduces is generated.
module CA33P.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA30B.Queries using (pick)
open import CA32Q.Queries using (R-two-hidden)

-- CA32Q's `two-hidden` with one draw more: each draw is hidden behind a coin of its own.
three-hidden : Nat → Nat → Nat → Pair
three-hidden t b c = bind u ⇐ upTo b inn (bind x ⇐ coin inn (bind y ⇐ pick x u 0 inn (bind v ⇐ upTo c inn (bind z ⇐ fresh coin inn (bind w ⇐ pick z v 0 inn
  (bind r ⇐ fresh (upTo c) inn (bind s ⇐ fresh coin inn (bind q ⇐ pick s r 0 inn settled (minus t (y + (w + q))) (pair y (w + q))))))))))

unquoteDecl three-hiddenᴸ three-hiddenᴱ R-three-hidden = certify R-two-hidden (quote three-hidden) three-hiddenᴸ three-hiddenᴱ R-three-hidden

unquoteDecl three-hidden-offer = hand-over R-three-hidden (quote three-hidden) three-hidden-offer

packed : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : _} → Offer e f → Bool
packed (checked _)  = true
packed (ordinary _) = false

has-package : packed three-hidden-offer ≡ true
has-package = refl
