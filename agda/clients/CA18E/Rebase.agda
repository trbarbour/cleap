{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18E, what is kept of a finished round of the hybrid search so that another caller
-- can use it. The answers and the questions are CA16C's `Run`. New here are the choices
-- that wait: each is kept with the decisions that THIS search made on the way, and without
-- those of the caller. `at` puts it into a caller's state. No proof is here.
module CA18E.Rebase where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (Trace ; each-of ; value)
open import CA14G.Machine using (Waiting ; waits ; onto ; module Keep)
open import CA16C.Footprint

-- An open choice that the limit left, with the search's own decisions, the newest first
record Owed (A : Set) : Set where
  constructor owes
  field
    own     : Decisions
    at-key  : ID
    if-left if-right : Tree A
open Owed public

at : {A : Set} → Decisions → Owed A → Waiting A
at ε (owes Δ i l r) = waits (Δ ++ ε) i l r

-- What waits when `walk n Δ δ t` is over, from left to right. It asks what `walk` asks.
owed          : {A : Set} → Nat → Decisions → Decisions → Tree A → List (Owed A)
owed-home     : {A : Set} → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → List (Owed A)
owed-incoming : {A : Set} → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → List (Owed A)
owed n Δ δ (ret _)        = []
owed n Δ δ (choice i l r) = owed-home (decided i Δ) n Δ δ i l r
owed n Δ δ fail           = []
owed-home (just false) n Δ δ i l r = owed n Δ δ l
owed-home (just true)  n Δ δ i l r = owed n Δ δ r
owed-home nothing      n Δ δ i l r = owed-incoming (decided i δ) n Δ δ i l r
owed-incoming (just false) n       Δ δ i l r = owed n Δ δ l
owed-incoming (just true)  n       Δ δ i l r = owed n Δ δ r
owed-incoming nothing      zero    Δ δ i l r = owes Δ i l r ∷ []
owed-incoming nothing      (suc n) Δ δ i l r = owed n ((i , false) ∷ Δ) δ l ++ owed n ((i , true) ∷ Δ) δ r

------------------------------------------------------------------------
-- Rounds

record Round (A : Set) : Set where
  constructor round
  field
    ran  : Run A              -- each answer with its own decisions, and all that was asked
    owing : List (Owed A)
open Round public

asks : {A : Set} → Round A → List Need
asks p = footprint (ran p)

-- The first round, with limit n
first : {A : Set} → Nat → Decisions → Tree A → Round A
first n δ t = round (recorded n δ t) (owed n [] δ t)

nothing-ran : {A : Set} → Run A
nothing-ran = run-of (outcome [] exhausted) []

-- The next one, with the limit raised by g + 1, from what the last one left. It doesn't
-- ask again for the key of a choice that waited.
next-run  : {A : Set} → Nat → Decisions → List (Owed A) → Run A
next-run g δ []                  = nothing-ran
next-run g δ (owes Δ i l r ∷ os) = beside (walk g ((i , false) ∷ Δ) δ l) (beside (walk g ((i , true) ∷ Δ) δ r) (next-run g δ os))
next-left : {A : Set} → Nat → Decisions → List (Owed A) → List (Owed A)
next-left g δ []                  = []
next-left g δ (owes Δ i l r ∷ os) = owed g ((i , false) ∷ Δ) δ l ++ (owed g ((i , true) ∷ Δ) δ r ++ next-left g δ os)

next : {A : Set} → Nat → Decisions → List (Owed A) → Round A
next g δ os = round (next-run g δ os) (next-left g δ os)

-- Several, one after the other, and everything that they asked
rounds : {A : Set} → List Nat → Decisions → List (Owed A) → List (Round A)
rounds []       δ os = []
rounds (g ∷ gs) δ os = next g δ os ∷ rounds gs δ (next-left g δ os)

all-asks : {A : Set} → List (Round A) → List Need
all-asks []       = []
all-asks (p ∷ ps) = asks p ++ all-asks ps

------------------------------------------------------------------------
-- The state of CA14G's machine that a caller with the decisions ε goes on from. `vs` are
-- the answers that it had before, the last one first.

given-by : {A : Set} → Round A → List A
given-by p = each-of value (answers (traces (ran p)))

restored : {A : Set} → List A → Decisions → Round A → Keep.State A
restored vs ε p = Keep.state (onto (given-by p) vs) [] (onto (each-of (at ε) (owing p)) [])
