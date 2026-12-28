{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, closed cases, each computed by Agda: a witness that the path which always goes
-- on misses, draws that exclude each other, CA30B's `both-after`, and hunts that stop.
module CA31C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA27B.Numbers using (go-on)
open import CA28O.Preset using (route-after)
open import CA30B.Controls using (args; breaks; both-searches)
open import CA30B.Queries using (both-after-offer; one-after-offer)
open import CA30Q.Controls using (unnamed; named; settled-first; witness; fresh; x₀)
open import CA30Q.Desk
open import CA31C.Hunt using (Reply; a-path; none; stopped)
open import CA31C.Look using (look)
open import CA31C.Use using (ask-hunted; settle-hunted)

-- What a hunt says, with the number of probes that it needed
data Says : Set where
  a-path-after nothing-after : Nat → Says
  stopped-after              : Nat → Says

says : (n r : Nat) → Decisions → Route → Says
says n r ρ plain           = nothing-after 0
says n r ρ (hints-for t P) = by (look r (go-on ρ) t P (support P) refl [] n)
  where
  less : Nat → Nat → Nat
  less a       zero    = a
  less zero    (suc b) = zero
  less (suc a) (suc b) = less a b
  by : {X : Set} → Reply X → Says
  by (a-path _ l) = a-path-after (less n l)
  by (none _ l)   = nothing-after (less n l)
  by stopped      = stopped-after n

the-route : Ask → Route
the-route (ask q k m δ ρ) = route-after δ (route (Posed.offer (pose q)) [] (Posed.args (pose q)))

has-both has-one : Nat → Nat → Route
has-both b c = route both-after-offer [] (args 0 b c)
has-one  b c = route one-after-offer [] (args 0 b c)

-- What the client knows before and after the original search
knows : (n r : Nat) → Ask → Verdict
knows n r (ask q k m δ ρ) = snd (ask-hunted k m n r (go-on ρ) (Posed.offer (pose q)) [] (Posed.args (pose q)) δ)

gives : (n r : Nat) → Ask → Outcome (Nat × Nat)
gives n r (ask q k m δ ρ) = settle-hunted k m n r (go-on ρ) (Posed.offer (pose q)) [] (Posed.args (pose q)) δ

not-known : Verdict
not-known = unknown too-little-fuel

------------------------------------------------------------------------
-- 1. MISSED BY THE USUAL PATH. In `bundle 0 1 0` the second draw comes with the greater value
-- of the first, and the path that always goes on doesn't meet it. The second probe does, and
-- so does the first, if two keys are decided at once.

missed : (witness unnamed ≡ false) × (says 0 0 [] (the-route unnamed) ≡ stopped-after 0) × (says 1 0 [] (the-route unnamed) ≡ stopped-after 1)
       × (says 2 0 [] (the-route unnamed) ≡ a-path-after 2) × (says 1 2 [] (the-route unnamed) ≡ a-path-after 1)
missed = refl , refl , refl , refl , refl

-- The client learns "cut" from it, and needs no second search.
client-learns : (knows 0 0 unnamed ≡ not-known) × (knows 1 0 unnamed ≡ not-known) × (knows 2 0 unnamed ≡ it-is cut)
              × (gives 0 0 unnamed ≡ outcome [] cut) × (gives 1 0 unnamed ≡ outcome [] cut) × (gives 2 0 unnamed ≡ outcome [] cut)
client-learns = refl , refl , refl , refl , refl , refl

-- A guide that is a witness is found by the first probe, and after the decision the usual path is one.
guided-there : (says 1 0 ((x₀ , false) ∷ []) (the-route unnamed) ≡ a-path-after 1) × (knows 1 0 named ≡ it-is cut) × (knows 1 0 settled-first ≡ it-is cut)
guided-there = refl , refl , refl

------------------------------------------------------------------------
-- 2. BRANCHES THAT EXCLUDE EACH OTHER. No path of `crossed` meets both draws. Four probes know
-- it, or one if all three keys are decided at once. Three probes don't know it.

opposite : Nat → Ask
opposite m = fresh (crossed 9) m

no-path : (says 3 0 [] (the-route (opposite 2)) ≡ stopped-after 3) × (says 4 0 [] (the-route (opposite 2)) ≡ nothing-after 4)
        × (says 9 2 [] (the-route (opposite 2)) ≡ nothing-after 2) × (says 9 3 [] (the-route (opposite 2)) ≡ nothing-after 1)
no-path = refl , refl , refl , refl

-- That there is no witness says nothing about the status: one of these searches ends, and
-- the other one is cut.
no-status : (knows 9 0 (opposite 2) ≡ not-known) × (gives 9 0 (opposite 2) ≡ outcome [] exhausted)
          × (knows 9 0 (opposite 1) ≡ not-known) × (gives 9 0 (opposite 1) ≡ outcome [] cut)
no-status = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. `both-after`. The search is cut with fuel for two of three keys, and still no path is a
-- witness. The hunt says so. Without a key for `v` there is one.

only-behind : (both-searches 2 [] breaks ≡ (cut , exhausted)) × (says 9 0 [] (has-both 1 1) ≡ nothing-after 4) × (says 9 3 [] (has-both 1 1) ≡ nothing-after 1)
only-behind = refl , refl , refl

neighbours : (says 9 0 [] (has-both 1 0) ≡ a-path-after 2) × (says 9 0 [] (has-one 1 0) ≡ a-path-after 2) × (says 9 0 [] (has-one 1 1) ≡ nothing-after 4)
neighbours = refl , refl , refl

------------------------------------------------------------------------
-- 4. Two wrong readings

-- "Stopped" as "there is none", and "there is none" as "the search ends"
hasty : Says → Says
hasty (stopped-after n) = nothing-after n
hasty s                 = s

ending : (n r : Nat) → Ask → Status
ending n r a = by (says n r [] (the-route a))
  where
  by : Says → Status
  by (nothing-after _) = exhausted
  by _                 = cut

both-wrong : (hasty (says 1 0 [] (the-route unnamed)) ≡ nothing-after 1) × (says 2 0 [] (the-route unnamed) ≡ a-path-after 2)
           × (ending 9 0 (opposite 1) ≡ exhausted) × (status (gives 9 0 (opposite 1)) ≡ cut)
both-wrong = refl , refl , refl , refl
