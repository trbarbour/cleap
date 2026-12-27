{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O, the queries that the landed ones lack. All that `unquoteDecl` introduces is
-- generated.
module CA27O.Queries where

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

-- The sum reads x, then y, then x again. So in the sum's list the keys of `y` are first, and
-- in the list of all draws those of `x`.
around : Nat → Nat → Nat → Pair
around t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + (y + x))) (pair x y))

-- No draw is in the sum.
nothing-due : Nat → Nat → Pair
nothing-due t u = bind w ⇐ upTo u inn settled (minus t 0) (pair w w)

-- One of two draws. Their keys are on different branches, and no way meets both.
one-of : Nat → Nat → Nat
one-of b c = upTo b ⁇ upTo c

forked : Nat → Nat → Nat → Pair
forked t b c = bind x ⇐ one-of b c inn settled (minus t (x + x)) (pair x x)

unquoteDecl aroundᴸ aroundᴱ R-around = certify R-shown (quote around) aroundᴸ aroundᴱ R-around
unquoteDecl nothing-dueᴸ nothing-dueᴱ R-nothing-due = certify R-around (quote nothing-due) nothing-dueᴸ nothing-dueᴱ R-nothing-due
unquoteDecl one-ofᴸ one-ofᴱ R-one-of = certify R-nothing-due (quote one-of) one-ofᴸ one-ofᴱ R-one-of
unquoteDecl forkedᴸ forkedᴱ R-forked = certify R-one-of (quote forked) forkedᴸ forkedᴱ R-forked

unquoteDecl around-offer = hand-over R-forked (quote around) around-offer
unquoteDecl nothing-due-offer = hand-over R-forked (quote nothing-due) nothing-due-offer
unquoteDecl forked-offer = hand-over R-forked (quote forked) forked-offer

-- Each of them has a package.
packed : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : _} → Offer e f → Bool
packed (checked _)  = true
packed (ordinary _) = false

all-packed : (packed around-offer ≡ true) × (packed nothing-due-offer ≡ true) × (packed forked-offer ≡ true)
all-packed = refl , refl , refl
