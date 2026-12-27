{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, the queries that the landed ones lack. All that `unquoteDecl` introduces is
-- generated.
module CA29S.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA25A.Queries using (R-shown)

-- One draws if `x` is zero, the other one if it isn't. Both repeat the key of `x`, and no
-- way meets both draws.
if-none if-some : Nat → Nat
if-none zero    = coin
if-none (suc _) = 0
if-some zero    = 0
if-some (suc _) = coin

crossed : Nat → Pair
crossed t = bind x ⇐ coin inn (bind y ⇐ if-none x inn (bind z ⇐ if-some x inn settled (minus t (y + (z + z))) (pair y z)))

-- `w` or nothing. If nothing is chosen, the keys of `w` are hidden here.
kept : Nat → Nat → Nat
kept w zero    = 0
kept w (suc _) = w

-- The sum reads `w` itself as well, or not.
kept-and-read kept-only : Nat → Nat → Pair
kept-and-read b t = bind w ⇐ upTo b inn (bind c ⇐ coin inn (bind x ⇐ kept w c inn settled (minus t (x + (w + w))) (pair x w)))
kept-only     b t = bind w ⇐ upTo b inn (bind c ⇐ coin inn (bind x ⇐ kept w c inn settled (minus t x) (pair x x)))

unquoteDecl if-noneᴸ if-noneᴱ R-if-none = certify R-shown (quote if-none) if-noneᴸ if-noneᴱ R-if-none
unquoteDecl if-someᴸ if-someᴱ R-if-some = certify R-if-none (quote if-some) if-someᴸ if-someᴱ R-if-some
unquoteDecl crossedᴸ crossedᴱ R-crossed = certify R-if-some (quote crossed) crossedᴸ crossedᴱ R-crossed
unquoteDecl keptᴸ keptᴱ R-kept = certify R-crossed (quote kept) keptᴸ keptᴱ R-kept
unquoteDecl kept-and-readᴸ kept-and-readᴱ R-kept-and-read = certify R-kept (quote kept-and-read) kept-and-readᴸ kept-and-readᴱ R-kept-and-read
unquoteDecl kept-onlyᴸ kept-onlyᴱ R-kept-only = certify R-kept-and-read (quote kept-only) kept-onlyᴸ kept-onlyᴱ R-kept-only

unquoteDecl crossed-offer = hand-over R-kept-only (quote crossed) crossed-offer
unquoteDecl kept-and-read-offer = hand-over R-kept-only (quote kept-and-read) kept-and-read-offer
unquoteDecl kept-only-offer = hand-over R-kept-only (quote kept-only) kept-only-offer

-- Each of them has a package.
packed : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : _} → Offer e f → Bool
packed (checked _)  = true
packed (ordinary _) = false

all-packed : (packed crossed-offer ≡ true) × (packed kept-and-read-offer ≡ true) × (packed kept-only-offer ≡ true)
all-packed = refl , refl , refl
