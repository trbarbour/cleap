{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C, closed cases, with the answers written by hand, and what a report of other
-- inputs would say. Last, a version that is right and holds more memory.
module CA25C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point)
open import CA19F.Queries using (wider-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel; Priced; Why; why)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Controls using (four)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search
open import CA22O.Use using (Indexes; indexes; gathering; solver; counted; sum-keys; made-on; from-outcome)
open import CA22O.Controls using (each-way; all-are)
open import CA23Q.Use using (ask-quick-one; ask-one; says-late; settle-late; told-late; settled-late; quick-one; whole-one)
open import CA25C.Session
open import CA25C.Right

three : List (Nat × Nat)
three = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

-- CA19F's `wider` with `x` at most 4, `y` at most 2, and an unused draw of at most `u`
replies : (budget fuel : Nat) → Evidence → (t u : Nat) → List Demand → List (List Reply)
replies k m v t u ds = each-way λ x → serve (open-session k m x v wider-offer [] (four t u 4 2)) ds

------------------------------------------------------------------------
-- 1. Orders, for every choice of the indexes. Six keys in the sum, nine in all.

quick-then-final : replies 99 6 all-draws 4 3 (quickly ∷ finally ∷ [])
                 ≡ all-are (both-told (three , unknown too-little-fuel) ∷ settled-as (outcome three exhausted) ∷ [])
quick-then-final = refl

final-then-quick : replies 99 6 all-draws 4 3 (finally ∷ quickly ∷ [])
                 ≡ all-are (settled-as (outcome three exhausted) ∷ both-told (three , unknown too-little-fuel) ∷ [])
final-then-quick = refl

-- Settling doesn't change what was known at once.
again-and-again : replies 99 6 none 4 3 (verdict-only ∷ finally ∷ verdict-only ∷ answers-only ∷ finally ∷ [])
                ≡ all-are (the-verdict (unknown no-evidence) ∷ settled-as (outcome three exhausted) ∷ the-verdict (unknown no-evidence)
                           ∷ the-answers three ∷ settled-as (outcome three exhausted) ∷ [])
again-and-again = refl

nothing-asked : replies 99 6 all-draws 4 3 [] ≡ all-are []
nothing-asked = refl

-- Refuted at the root, and cut when it is settled
all-skipped : replies 99 5 the-sum's 9 0 (quickly ∷ finally ∷ []) ≡ all-are (both-told ([] , unknown too-little-fuel) ∷ settled-as (outcome [] cut) ∷ [])
all-skipped = refl

-- Nothing is skipped: no choice is in the sum, and there is no fuel for the unused draw.
nothing-skipped : each-way (λ x → serve (open-session 99 0 x all-draws wider-offer [] (four 0 3 0 0)) (quickly ∷ finally ∷ []))
                ≡ all-are (both-told ((0 , 0) ∷ [] , it-is exhausted) ∷ settled-as (outcome ((0 , 0) ∷ []) exhausted) ∷ [])
nothing-skipped = refl

-- With no budget the solver refutes nothing, so nothing is skipped either. The walk finds its cut.
no-budget : replies 0 5 the-sum's 9 0 (quickly ∷ finally ∷ []) ≡ all-are (both-told ([] , it-is cut) ∷ settled-as (outcome [] cut) ∷ [])
no-budget = refl

-- No package
ordinary : each-way (λ x → serve (open-session 99 5 x the-sum's area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) (finally ∷ quickly ∷ []))
         ≡ all-are (settled-as (outcome ((2 , 2) ∷ []) exhausted) ∷ both-told ((2 , 2) ∷ [] , it-is exhausted) ∷ [])
ordinary = refl

------------------------------------------------------------------------
-- 2. A stale report. Without the index, results kept for other inputs would be used. For
-- each input there is a query where that is wrong.

both-indexes : Indexes
both-indexes = indexes true true

kept-for : (budget fuel : Nat) → Evidence → (t : Nat) → Kept
kept-for k m v t = results (open-session k m both-indexes v wider-offer [] (four t 0 4 2))

stale-fuel : (final-of (kept-for 99 5 the-sum's 9) ≡ outcome [] cut) × (ask-one 99 6 both-indexes the-sum's wider-offer [] (four 9 0 4 2) ≡ outcome [] exhausted)
stale-fuel = refl , refl

stale-query : (final-of (kept-for 99 6 the-sum's 9) ≡ outcome [] exhausted) × (ask-one 99 6 both-indexes the-sum's wider-offer [] (four 4 0 4 2) ≡ outcome three exhausted)
stale-query = refl , refl

-- The budget and the evidence show only in the verdict.
stale-budget : (quick-of (kept-for 99 5 the-sum's 9) ≡ ([] , unknown too-little-fuel))
             × (ask-quick-one 0 5 both-indexes the-sum's wider-offer [] (four 9 0 4 2) ≡ ([] , it-is cut))
stale-budget = refl , refl

stale-evidence : (quick-of (kept-for 99 6 none 9) ≡ ([] , unknown no-evidence))
               × (ask-quick-one 99 6 both-indexes the-sum's wider-offer [] (four 9 0 4 2) ≡ ([] , it-is exhausted))
stale-evidence = refl , refl

------------------------------------------------------------------------
-- 3. A version with two values, one for the verdict and one for the settled status. The
-- replies are the same, and nobody sees the difference but in the memory: while it settles,
-- the verdict that isn't asked for yet refers to every skipped subtree.

data Apart : Set where
  apart : (answers : List (Nat × Nat)) (verdict : Verdict) (settled : Status) → Apart

quick-apart : Apart → List (Nat × Nat) × Verdict
quick-apart (apart xs v s) = xs , v

final-apart : Apart → Outcome (Nat × Nat)
final-apart (apart xs v s) = outcome xs s

serve-apart : Apart → List Demand → List Reply
serve-apart K []       = []
serve-apart K (d ∷ ds) = reply d (quick-apart K) (final-apart K) ∷ serve-apart K ds

module _ (k m : Nat) where

  apart-with : {n : Nat} → Why → Made n (Nat × Nat) → Bool → Apart
  apart-with y (made xs w us) b = apart xs (says-late w us b y) (both w (settle-late us b))

  apart-made : {n : Nat} → Priced → Made n (Nat × Nat) → Apart
  apart-made js R = apart-with (why js) R (has-fuel js m)

  apart-on : Indexes → Evidence → Nat → Point → List ID → Apart
  apart-on x v t P ks = apart-made (counted (gathering x) v P ks) (made-on k m (solver x) ks t P)

  apart-outcome : Outcome (Nat × Nat) → Apart
  apart-outcome (outcome xs s) = apart xs (it-is s) s

  keep-apart : Indexes → Evidence → Route → Tree (Nat × Nat) → Apart
  keep-apart x v (hints-for t P) T = apart-on x v t P (sum-keys (gathering x) P)
  keep-apart x v plain           T = apart-outcome (search m [] T)

  private
    results-made : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → (quick-apart (apart-made js R) ≡ told-late m js R) × (final-apart (apart-made js R) ≡ settled-late m js R)
    results-made js (made xs w us) = refl , refl

    results-plain : (r : Outcome (Nat × Nat)) → (quick-apart (apart-outcome r) ≡ from-outcome r) × (final-apart (apart-outcome r) ≡ r)
    results-plain (outcome xs s) = refl , refl

  apart-same : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat))
             → (quick-apart (keep-apart x v r T) ≡ quick-one k m x v r T) × (final-apart (keep-apart x v r T) ≡ whole-one k m x v r T)
  apart-same x v (hints-for t P) T = results-made (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
  apart-same x v plain           T = results-plain (search m [] T)
