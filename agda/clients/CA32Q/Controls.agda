{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, closed cases, each computed by Agda: a path that leaves the usual one twice,
-- a credit that is just enough and one unit less, a case where the hunt wins, and one where
-- it loses no more than its credit.
module CA32Q.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; find)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (visits; skipped)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Support using (support)
open import CA20F.Use using (report-on)
open import CA27B.Numbers using (go-on)
open import CA30B.Controls using (args)
open import CA30Q.Controls using (ended; mixed; fresh)
open import CA30Q.Desk
open import CA31B.Visits using (settling; all-nodes)
open import CA31C.Controls using (the-route; opposite)
open import CA31Q.Controls using (long)
open import CA32C.Cost using (over)
open import CA32C.Indexed using (Says; path; none; stopped)
open import CA32Q.Credit using (cost; hunt-walks)
open import CA32Q.Desk
open import CA32Q.Join using (start; ask-capped)
open import CA32Q.Metered using (hunt)
open import CA32Q.Queries using (two-hidden-offer)

-- What a hunt with so many probes and this credit says: with a word, the probes that it
-- needed, and the credit that is left
data Seen : Set where
  a-path no-path : (probes left : Nat) → Seen
  not-ended      : (left : Nat) → Seen

private
  less : Nat → Nat → Nat
  less a       zero    = a
  less zero    (suc b) = zero
  less (suc a) (suc b) = less a b

-- Always the usual path, unless something else is said
says : (n c : Nat) → Decisions → Route → Seen
says n c ρ plain           = no-path 0 c
says n c ρ (hints-for t P) = by (hunt (go-on ρ) n (start t P (support P)) c)
  where
  by : Says × Nat → Seen
  by (path _ l , d) = a-path (less n l) d
  by (none l   , d) = no-path (less n l) d
  by (stopped  , d) = not-ended d

-- What the whole hunt costs
costs : Nat → Decisions → Route → Nat
costs n ρ plain           = 0
costs n ρ (hints-for t P) = over (go-on ρ) (cost (go-on ρ)) n (start t P (support P))

-- The nodes that the first search visits, the choices that the hunt passes, the nodes that
-- settling visits if there is no path, and those of the ordinary search
record Work : Set where
  constructor work
  field first hunting settled whole : Nat

work-on : (k m n c : Nat) → Decisions → Route → Work
work-on k m n c ρ (hints-for t P) = let R = report-on k m t P in work (visits R) (hunt-walks (go-on ρ) n (start t P (support P)) c) (settling (skipped R)) (all-nodes k m t P)
work-on k m n c ρ plain           = work 0 0 0 0

work-of : (n c : Nat) → Ask → Work
work-of n c a@(ask q k m δ ρ) = work-on k m n c ρ (the-route a)

two-route : Nat → Nat → Route
two-route b c = route two-hidden-offer [] (args 9 b c)

-- The client for that query, with this much fuel
two-reply : (n c m : Nat) → Outcome (Nat × Nat)
two-reply n c m = ask-capped 9 m n c (go-on []) two-hidden-offer [] (args 9 1 1) []

------------------------------------------------------------------------
-- 1. TWO DEPARTURES. Each draw is hidden behind a coin of its own, and the usual path hides
-- both. All parts that leave it once come before the one that leaves it twice, so this takes
-- five probes. The whole hunt costs 97.

twice-away : (says 1 999 [] (two-route 1 1) ≡ not-ended 975) × (says 4 999 [] (two-route 1 1) ≡ not-ended 918) × (says 5 999 [] (two-route 1 1) ≡ a-path 5 902) × (costs 5 [] (two-route 1 1) ≡ 97)
twice-away = refl , refl , refl , refl

-- ONE UNIT LESS, and the hunt is interrupted. More probes don't help then.
just-enough : (says 5 97 [] (two-route 1 1) ≡ a-path 5 0) × (says 5 96 [] (two-route 1 1) ≡ not-ended 0) × (says 999 96 [] (two-route 1 1) ≡ not-ended 0) × (says 999 0 [] (two-route 1 1) ≡ not-ended 0)
just-enough = refl , refl , refl , refl

-- The reply doesn't show it. With two units of fuel the search is cut, and with four it ends.
same-replies : (two-reply 5 97 2 ≡ outcome [] cut) × (two-reply 5 96 2 ≡ outcome [] cut) × (two-reply 5 0 2 ≡ outcome [] cut) × (two-reply 5 97 4 ≡ outcome [] exhausted) × (two-reply 5 0 4 ≡ outcome [] exhausted)
same-replies = refl , refl , refl , refl , refl

-- An interrupted hunt passes no more choices than it could pay for.
interrupted : (work-on 9 2 9 97 [] (two-route 1 1) ≡ work 0 7 7 7) × (work-on 9 2 9 20 [] (two-route 1 1) ≡ work 0 2 7 7)
interrupted = refl , refl

------------------------------------------------------------------------
-- 2. A CASE WHERE THE HUNT WINS, CA31Q's: 23 choices for 84 nodes. All that it reads and
-- writes costs 246. With 50 it is lost, after 6 choices.

wins : (says 9 246 [] (the-route long) ≡ a-path 2 0) × (work-of 9 246 long ≡ work 0 23 84 84) × (capped-reply 9 246 long ≡ outcome [] cut)
wins = refl , refl , refl

too-little : (says 9 50 [] (the-route long) ≡ not-ended 0) × (work-of 9 50 long ≡ work 0 6 84 84) × (capped-reply 9 50 long ≡ outcome [] cut)
too-little = refl , refl , refl

------------------------------------------------------------------------
-- 3. A CASE WHERE IT LOSES. No path of `crossed` is a witness. Without a limit 12 choices are
-- lost, and with a credit of 10 there are 3.

loses : (says 9 64 [] (the-route (opposite 1)) ≡ no-path 4 0) × (work-of 9 64 (opposite 1) ≡ work 0 12 4 4) × (work-of 9 10 (opposite 1) ≡ work 0 3 4 4) × (work-of 9 0 (opposite 1) ≡ work 0 0 4 4)
loses = refl , refl , refl , refl

no-path-right : (capped-reply 9 64 (opposite 1) ≡ outcome [] cut) × (capped-reply 9 10 (opposite 1) ≡ outcome [] cut) × (capped-reply 9 64 (opposite 2) ≡ outcome [] exhausted) × (capped-reply 9 10 ended ≡ outcome [] exhausted)
no-path-right = refl , refl , refl , refl

on-the-page : (total (capped-page 0 0 mixed) ≡ (3 , cut)) × (total (capped-page 9 60 mixed) ≡ (3 , cut))
on-the-page = refl , refl

------------------------------------------------------------------------
-- 4. A wrong reading: an interruption as "the search ends"

hasty : Seen → Status
hasty (a-path _ _)  = cut
hasty (no-path _ _) = exhausted
hasty (not-ended _) = exhausted

wrong : (hasty (says 5 97 [] (two-route 1 1)) ≡ cut) × (hasty (says 5 96 [] (two-route 1 1)) ≡ exhausted) × (status (two-reply 5 96 2) ≡ cut)
wrong = refl , refl , refl
