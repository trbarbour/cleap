{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, the part that runs. A waiting item of CA20D's account stands for a set of
-- assignments to the caller's word of keys: all that agree with the decisions it keeps. Its
-- weight is their number, read off those decisions. Nothing below the item is listed.
-- `stands-for` says which halted ends of the search it replaces, and is only for the proofs.
module CA22D.Stands where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA19B.Table using (power)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends)
open import CA20D.Account

private variable
  A : Set

------------------------------------------------------------------------
-- The weight of an item, and one walk along the items that adds the weights up. The second
-- number of the walk is how many items it has looked at.

weight : (m : Nat) → Keys m → Held A → Nat
weight m ws h = power (need m (decisions h) ws)

record Tally : Set where
  constructor tally
  field
    sum visits : Nat
open Tally public

count-in : Nat → Tally → Tally
count-in w (tally s v) = tally (w + s) (suc v)

weigh : (m : Nat) → Keys m → List (Held A) → Tally
weigh m ws []       = tally 0 0
weigh m ws (h ∷ hs) = count-in (weight m ws h) (weigh m ws hs)

-- For a run: how many assignments halt
halting : (m : Nat) → Keys m → Nat → Decisions → Plan A → Tally
halting m ws f δ p = weigh m ws (waiting (account f δ [] p))

------------------------------------------------------------------------
-- Routes. An item's position has a step for every split. The route of an end has a step only
-- for a draw of an open key. So steps on decided keys are dropped, one after the other.

drop-preset  : Decisions → Route → Route
drop-presetC : Maybe Bool → Decisions → ID → Bool → Route → Route
drop-preset δ []            = []
drop-preset δ ((i , b) ∷ r) = drop-presetC (decided i δ) δ i b r
drop-presetC (just _) δ i b r = drop-preset δ r
drop-presetC nothing  δ i b r = (i , b) ∷ drop-preset ((i , b) ∷ δ) r

------------------------------------------------------------------------
-- The halted ends that an item stands for

if-halted : Kind A → Route → List Route
if-halted (won _) r = []
if-halted lost    r = []
if-halted halted  r = r ∷ []

halted-routes : List (End A) → List Route
halted-routes es = each es λ e → if-halted (snd e) (fst e)

minus : Nat → Nat → Nat
minus n       zero    = n
minus zero    (suc k) = zero
minus (suc n) (suc k) = minus n k

-- The units that a block has got already
paid-in : Held A → Nat
paid-in (held δ π (unsplit i p q))    = 0
paid-in (held δ π (part n ks gs g m)) = minus (need n δ ks) (suc m)

-- The ways through the draws that are paid
prefixes : Held A → List Route
prefixes h = halted-routes (ends (paid-in h) (decisions h) (tree (plan-of (work h))))

stands-for : Decisions → Held A → List Route
stands-for δ₀ h = map (drop-preset δ₀ (position h) ++_) (prefixes h)
