{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B, closed cases, with the replies written by hand: the case where only the
-- improved client knows the status, one where neither does, and what a handle of the other
-- client would say. Last, the control that keeps two values.
module CA29B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (it-is; not-known)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA19F.Queries using (wider-offer; area-offer)
open import CA20F.Judge using (Priced)
open import CA22O.Search
open import CA22O.Use using (sum-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late)
open import CA24P.Package using (without-reason)
open import CA25A.Use using (led-by)
open import CA25C.Controls using (Apart; quick-apart; final-apart; apart-made; apart-outcome)
open import CA25C.Session using (Kept)
open import CA26O.Use using (leader)
open import CA26P.Controls using (four; three)
import CA19F.Improved as Improved
open import CA29B.Session

replies : Policy → (budget fuel t u : Nat) → List Demand → List Reply
replies p k m t u ds = serve (open-session p k m wider-offer [] (four t u)) ds

all-orders : List Demand
all-orders = quickly ∷ finally ∷ finally ∷ quickly ∷ []

------------------------------------------------------------------------
-- 1. Six keys in the sum, three that nothing reads, and fuel for six. The default client
-- doesn't tell the status, and the improved one does.

default-unknown : replies standard 99 6 4 3 all-orders ≡ told (three , not-known) ∷ settled-as (outcome three exhausted) ∷ settled-as (outcome three exhausted) ∷ told (three , not-known) ∷ []
default-unknown = refl

improved-known : replies improved 99 6 4 3 all-orders ≡ told (three , it-is exhausted) ∷ settled-as (outcome three exhausted) ∷ settled-as (outcome three exhausted) ∷ told (three , it-is exhausted) ∷ []
improved-known = refl

final-first : replies improved 99 6 4 3 (finally ∷ quickly ∷ []) ≡ settled-as (outcome three exhausted) ∷ told (three , it-is exhausted) ∷ []
final-first = refl

------------------------------------------------------------------------
-- 2. Fuel for five. The improved client doesn't know it either, and says so after settling too.

still-unknown : replies improved 99 5 4 3 all-orders ≡ told (three , not-known) ∷ settled-as (outcome three cut) ∷ settled-as (outcome three cut) ∷ told (three , not-known) ∷ []
still-unknown = refl

nothing-asked : replies improved 99 5 4 3 [] ≡ []
nothing-asked = refl

-- With no budget nothing is refuted, and the walk finds its cut.
no-budget : replies improved 0 5 9 0 (quickly ∷ finally ∷ []) ≡ told ([] , it-is cut) ∷ settled-as (outcome [] cut) ∷ []
no-budget = refl

-- No package
ordinary : serve (open-session improved 99 5 area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) (finally ∷ quickly ∷ [])
         ≡ settled-as (outcome ((2 , 2) ∷ []) exhausted) ∷ told ((2 , 2) ∷ [] , it-is exhausted) ∷ []
ordinary = refl

------------------------------------------------------------------------
-- 3. What a handle keeps for one client and the other: the outcome is the same, and what is
-- told is not.

kept-for : Policy → (budget fuel t : Nat) → Kept
kept-for p k m t = results (open-session p k m wider-offer [] (four t 3))

other-client : (serve-kept (kept-for standard 99 6 4) (finally ∷ []) ≡ serve-kept (kept-for improved 99 6 4) (finally ∷ []))
             × (quick-from (kept-for standard 99 6 4) ≡ (three , not-known)) × (Improved.ask-quick 99 6 wider-offer [] (four 4 3) ≡ (three , it-is exhausted))
other-client = refl , refl , refl

------------------------------------------------------------------------
-- 4. Two values, one for what is told and one for the settled status, as in CA25C and CA26P.
-- The replies are the same. The difference is in the memory, if the outcome comes first.

module _ (k m : Nat) where

  private
    once : {A B : Set} → (A → B) → A → B
    once f x = f x

  apart-keys : Nat → Point → List ID → Apart
  apart-keys t P ks = once (apart-made k m (just ks)) (made-on k m true (led-by (leader true P) ks) t P)

  keep-apart : Route → Tree (Nat × Nat) → Apart
  keep-apart (hints-for t P) T = once (apart-keys t P) (sum-keys true P)
  keep-apart plain           T = once (apart-outcome k m) (search m [] T)

  private
    results-made : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → (quick-apart (apart-made k m js R) ≡ told-late m js R) × (final-apart (apart-made k m js R) ≡ settled-late m js R)
    results-made js (made xs w us) = refl , refl

    erased : {p q : List (Nat × Nat) × _} → p ≡ q → without-reason p ≡ without-reason q
    erased refl = refl

  apart-same : (r : Route) (T : Tree (Nat × Nat)) → (without-reason (quick-apart (keep-apart r T)) ≡ Improved.quick k m r T) × (final-apart (keep-apart r T) ≡ Improved.whole k m r T)
  apart-same (hints-for t P) T = erased (fst both-results) , snd both-results
    where both-results = results-made (just (sum-keys true P)) (made-on k m true (led-by (leader true P) (sum-keys true P)) t P)
  apart-same plain           T = by (search m [] T)
    where
    by : (r : Outcome (Nat × Nat)) → (without-reason (quick-apart (apart-outcome k m r)) ≡ without-reason (from-outcome r)) × (final-apart (apart-outcome k m r) ≡ r)
    by (outcome xs s) = refl , refl
