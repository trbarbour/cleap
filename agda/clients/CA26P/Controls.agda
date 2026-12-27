{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P, closed cases, with the replies written by hand, and what a report of other
-- inputs would say. Last, CA25C's version with two values, on the installed client's keys.
module CA26P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Client using (Route; hints-for; plain; ask-quick; ask; quick; whole)
open import CA19F.Program using (Point)
open import CA19F.Queries using (wider-offer; area-offer)
open import CA20F.Judge using (Priced)
open import CA22O.Search
open import CA22O.Use using (draw-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late)
open import CA24P.Package using (without-reason)
open import CA25C.Session using (Kept; final-of)
open import CA25C.Controls using (Apart; quick-apart; final-apart; apart-made; apart-outcome)
open import CA26P.Session

-- CA19F's `wider`: `x` is at most 4 and `y` at most 2. Nothing uses the third draw, which is
-- at most `u`.
four : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
four t u = (((tt , numᴸ t) , numᴸ u) , numᴸ 4) , numᴸ 2

three : List (Nat × Nat)
three = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

replies : (budget fuel t u : Nat) → List Demand → List Reply
replies k m t u ds = serve (open-session k m wider-offer [] (four t u)) ds

------------------------------------------------------------------------
-- 1. Orders. Nine keys in all, and fuel for six: the status isn't told.

quick-then-final : replies 99 6 4 3 (quickly ∷ finally ∷ []) ≡ told (three , not-known) ∷ settled-as (outcome three exhausted) ∷ []
quick-then-final = refl

final-then-quick : replies 99 6 4 3 (finally ∷ quickly ∷ []) ≡ settled-as (outcome three exhausted) ∷ told (three , not-known) ∷ []
final-then-quick = refl

settled-twice : replies 99 6 4 3 (finally ∷ finally ∷ quickly ∷ finally ∷ [])
              ≡ settled-as (outcome three exhausted) ∷ settled-as (outcome three exhausted) ∷ told (three , not-known) ∷ settled-as (outcome three exhausted) ∷ []
settled-twice = refl

nothing-asked : replies 99 6 4 3 [] ≡ []
nothing-asked = refl

-- Refuted at the root, and cut when it is settled
all-skipped : replies 99 5 9 0 (finally ∷ quickly ∷ []) ≡ settled-as (outcome [] cut) ∷ told ([] , not-known) ∷ []
all-skipped = refl

-- With no budget nothing is refuted, and the walk finds its cut.
no-budget : replies 0 5 9 0 (quickly ∷ finally ∷ []) ≡ told ([] , it-is cut) ∷ settled-as (outcome [] cut) ∷ []
no-budget = refl

-- No package
ordinary : serve (open-session 99 5 area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) (finally ∷ quickly ∷ [])
         ≡ settled-as (outcome ((2 , 2) ∷ []) exhausted) ∷ told ((2 , 2) ∷ [] , it-is exhausted) ∷ []
ordinary = refl

------------------------------------------------------------------------
-- 2. A wrong input. For the query, the fuel and the budget there is a case where a report
-- made for another one gives a wrong reply.

kept-for : (budget fuel t : Nat) → Kept
kept-for k m t = results (open-session k m wider-offer [] (four t 0))

wrong-query : (final-of (kept-for 99 6 9) ≡ outcome [] exhausted) × (ask 99 6 wider-offer [] (four 4 0) ≡ outcome three exhausted)
wrong-query = refl , refl

wrong-fuel : (final-of (kept-for 99 5 9) ≡ outcome [] cut) × (ask 99 6 wider-offer [] (four 9 0) ≡ outcome [] exhausted)
wrong-fuel = refl , refl

wrong-budget : (quick-from (kept-for 99 5 9) ≡ ([] , not-known)) × (ask-quick 0 5 wider-offer [] (four 9 0) ≡ ([] , it-is cut))
wrong-budget = refl , refl

------------------------------------------------------------------------
-- 3. Two values, one for what is told and one for the settled status. The replies are the
-- same. The difference is in the memory of the compiled program, if the outcome comes first.

module _ (k m : Nat) where

  private
    once : {A B : Set} → (A → B) → A → B
    once f x = f x

  apart-keys : Nat → Point → List ID → Apart
  apart-keys t P ks = once (apart-made k m (just ks)) (made-on k m true ks t P)

  keep-apart : Route → Tree (Nat × Nat) → Apart
  keep-apart (hints-for t P) T = once (apart-keys t P) (draw-keys true P)
  keep-apart plain           T = once (apart-outcome k m) (search m [] T)

  private
    results-made : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → (quick-apart (apart-made k m js R) ≡ told-late m js R) × (final-apart (apart-made k m js R) ≡ settled-late m js R)
    results-made js (made xs w us) = refl , refl

    results-plain : (r : Outcome (Nat × Nat)) → (without-reason (quick-apart (apart-outcome k m r)) ≡ without-reason (from-outcome r)) × (final-apart (apart-outcome k m r) ≡ r)
    results-plain (outcome xs s) = refl , refl

    erased : {p q : List (Nat × Nat) × _} → p ≡ q → without-reason p ≡ without-reason q
    erased refl = refl

  apart-same : (r : Route) (T : Tree (Nat × Nat)) → (without-reason (quick-apart (keep-apart r T)) ≡ quick k m r T) × (final-apart (keep-apart r T) ≡ whole k m r T)
  apart-same (hints-for t P) T = erased (fst both-results) , snd both-results
    where both-results = results-made (just (draw-keys true P)) (made-on k m true (draw-keys true P) t P)
  apart-same plain           T = results-plain (search m [] T)
