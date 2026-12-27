{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B, the queries. All that `unquoteDecl` introduces is generated.
module CA30B.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA29S.Queries using (if-none; if-some; R-kept-only)

-- `u` or `v`, as `x` says. No path of this number meets the keys of both.
pick : Nat → Nat → Nat → Nat
pick zero    u v = u
pick (suc _) u v = v

-- The guard reads one of them, and the answer has both.
both-after : Nat → Nat → Nat → Pair
both-after t b c = bind u ⇐ upTo b inn (bind v ⇐ upTo c inn (bind x ⇐ coin inn (bind y ⇐ pick x u v inn settled (minus t y) (pair u v))))

-- The same guard. The answer has only what the guard read.
one-after : Nat → Nat → Nat → Pair
one-after t b c = bind u ⇐ upTo b inn (bind v ⇐ upTo c inn (bind x ⇐ coin inn (bind y ⇐ pick x u v inn settled (minus t y) (pair y y))))

-- CA29S's `crossed`, and a draw that only the answer reads
spare-after : Nat → Pair
spare-after t = bind x ⇐ coin inn (bind y ⇐ if-none x inn (bind z ⇐ if-some x inn (bind w ⇐ fresh coin inn settled (minus t (y + z)) (pair y w))))

unquoteDecl pickᴸ pickᴱ R-pick = certify R-kept-only (quote pick) pickᴸ pickᴱ R-pick
unquoteDecl both-afterᴸ both-afterᴱ R-both-after = certify R-pick (quote both-after) both-afterᴸ both-afterᴱ R-both-after
unquoteDecl one-afterᴸ one-afterᴱ R-one-after = certify R-both-after (quote one-after) one-afterᴸ one-afterᴱ R-one-after
unquoteDecl spare-afterᴸ spare-afterᴱ R-spare-after = certify R-one-after (quote spare-after) spare-afterᴸ spare-afterᴱ R-spare-after

unquoteDecl both-after-offer = hand-over R-spare-after (quote both-after) both-after-offer
unquoteDecl one-after-offer = hand-over R-spare-after (quote one-after) one-after-offer
unquoteDecl spare-after-offer = hand-over R-spare-after (quote spare-after) spare-after-offer

packed : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : _} → Offer e f → Bool
packed (checked _)  = true
packed (ordinary _) = false

all-packed : (packed both-after-offer ≡ true) × (packed one-after-offer ≡ true) × (packed spare-after-offer ≡ true)
all-packed = refl , refl , refl
