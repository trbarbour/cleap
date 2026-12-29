{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P, closed cases, each computed by Agda: what one round costs, a path that four
-- rounds don't pay for, and one that they do.
module CA33P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; find)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Support using (support)
open import CA27B.Numbers using (go-on)
open import CA30B.Controls using (args)
open import CA31C.Controls using (the-route; opposite)
open import CA31Q.Controls using (long)
open import CA32Q.Controls using (Seen; a-path; no-path; not-ended; says; costs; two-route)
open import CA32Q.Queries using (two-hidden-offer)
open import CA33P.Queries using (three-hidden-offer)
open import CA33P.Rule using (one-round; rounds; ask-ruled; CreditRule; four-rounds)

round-of : Route → Nat
round-of plain           = 0
round-of (hints-for t P) = one-round (support P)

three-route : Nat → Nat → Route
three-route b c = route three-hidden-offer [] (args 9 b c)

-- The clients for these two queries, with this much fuel
two-reply three-reply : CreditRule → Nat → Outcome (Nat × Nat)
two-reply   rule m = ask-ruled rule 9 m (go-on []) two-hidden-offer   [] (args 9 1 1) []
three-reply rule m = ask-ruled rule 9 m (go-on []) three-hidden-offer [] (args 9 1 1) []

------------------------------------------------------------------------
-- 1. FOUR ROUNDS ARE ENOUGH for `two-hidden`: a round costs 52, and the hunt 97. One is not.

two-away : (round-of (two-route 1 1) ≡ 52) × (costs 99 [] (two-route 1 1) ≡ 97) × (says 208 208 [] (two-route 1 1) ≡ a-path 5 111) × (says 52 52 [] (two-route 1 1) ≡ not-ended 0)
two-away = refl , refl , refl , refl

-- The same for CA31Q's long query, which leaves the usual path once: 105 and 246
long-away : (round-of (the-route long) ≡ 105) × (costs 99 [] (the-route long) ≡ 246) × (says 420 420 [] (the-route long) ≡ a-path 2 174)
long-away = refl , refl , refl

------------------------------------------------------------------------
-- 2. FOUR ROUNDS ARE NOT ALWAYS ENOUGH. "If there is a path, the rule finds it" is false:
-- the path of `three-hidden` leaves the usual one three times. The hunt costs 446, and four
-- rounds are 420. Five are enough. What holds is `Right.if-covered`.

three-away : (round-of (three-route 1 1) ≡ 105) × (costs 999 [] (three-route 1 1) ≡ 446) × (says 420 420 [] (three-route 1 1) ≡ not-ended 0) × (says 525 525 [] (three-route 1 1) ≡ a-path 14 79)
three-away = refl , refl , refl , refl

-- The reply doesn't show it. With three units of fuel the search is cut, with six it ends.
same-replies : (three-reply four-rounds 3 ≡ outcome [] cut) × (three-reply (rounds 5) 3 ≡ outcome [] cut) × (three-reply (rounds 0) 3 ≡ outcome [] cut)
             × (three-reply four-rounds 6 ≡ outcome [] exhausted) × (three-reply (rounds 5) 6 ≡ outcome [] exhausted) × (two-reply four-rounds 2 ≡ outcome [] cut)
same-replies = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. A wrong reading: "nothing found for that price" as "there is no path", and so as a
-- search that ends

hasty : Seen → Status
hasty (a-path _ _)  = cut
hasty (no-path _ _) = exhausted
hasty (not-ended _) = exhausted

wrong : (hasty (says 420 420 [] (three-route 1 1)) ≡ exhausted) × (status (three-reply four-rounds 3) ≡ cut) × (hasty (says 525 525 [] (three-route 1 1)) ≡ cut)
wrong = refl , refl , refl
