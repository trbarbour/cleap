{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K, closed cases, with the answers written by hand, and a control that makes its
-- report twice. The control has the same values. So Agda can't tell it from `quick-once`,
-- and only ca21k/run.py does, by counting.
module CA21K.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (choiceᴺ)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune
open import CA18B.Hints using (size; key)
open import CA19F.Program using (keys-of)
open import CA19F.Package using (Route; hints-for; plain; route; tree; report-at)
open import CA19F.Queries
open import CA21K.Once

------------------------------------------------------------------------
-- 1. The control: each part of the result names the report, or the outcome, for itself.

module _ (k m : Nat) where

  quick-twice : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick-twice (hints-for n P) T = found (report-at k m n P) , status-known (size (keys-of P)) (key (keys-of P)) k (report-at k m n P)
  quick-twice plain           T = answers (search m [] T) , it-is (status (search m [] T))

  same-twice : (r : Route) (T : Tree (Nat × Nat)) → quick-twice r T ≡ quick-once k m r T
  same-twice (hints-for n P) T = refl
  same-twice plain           T = refl

  -- The replacement without the helper `once`. How often it searches is for the compiler to
  -- say. ca21k/observed.txt has what this one does.
  quick-bare : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick-bare (hints-for n P) T = from-report (size (keys-of P)) (key (keys-of P)) k (report-at k m n P)
  quick-bare plain           T = from-outcome (search m [] T)

  same-bare : (r : Route) (T : Tree (Nat × Nat)) → quick-bare r T ≡ quick-once k m r T
  same-bare (hints-for n P) T = refl
  same-bare plain           T = refl

------------------------------------------------------------------------
-- 2. Each kind of result

three : (a b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three a b c = ((tt , numᴸ a) , numᴸ b) , numᴸ c

-- A dependent draw: `x` at most 2, `y` at most `x`, `z` at most 2, and `x + 2y + 1 + 3z` is 7.
answers-and-status : ask-once 99 6 bundle-offer [] (three 2 7 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted)
answers-and-status = refl

-- Refuted at the root: no node is visited. Nine is more than all coins.
refuted-at-once : (ask-once 99 6 change-offer [] (three 9 4 2) ≡ ([] , it-is exhausted)) × (ask-once 99 5 change-offer [] (three 9 4 2) ≡ ([] , not-known))
refuted-at-once = refl , refl

-- Cut in the part that is walked
cut-in-the-walk : ask-once 99 3 change-offer [] (three 4 4 2) ≡ ((4 , 0) ∷ [] , it-is cut)
cut-in-the-walk = refl

-- Everything is found, and the status isn't known, because of an unused draw.
unknown-status : ask-once 99 6 wider-offer [] ((((tt , numᴸ 4) , numᴸ 3) , numᴸ 4) , numᴸ 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , not-known)
unknown-status = refl

-- The ordinary route: a query without a package, and a target that is a choice
fallback : (route area-offer [] (three 4 2 3) ≡ plain) × (ask-once 99 5 area-offer [] (three 4 2 3) ≡ ((2 , 2) ∷ [] , it-is exhausted))
         × (ask-once 99 2 area-offer [] (three 4 2 3) ≡ ([] , it-is cut))
fallback = refl , refl , refl

open-target : let γ = ((tt , choiceᴺ (true ∷ []) (numᴸ 9) (numᴸ 8)) , numᴸ 4) , numᴸ 2 in
              (route change-offer (left []) γ ≡ plain) × (ask-once 99 9 change-offer (left []) γ ≡ ((4 , 2) ∷ [] , it-is exhausted))
open-target = refl , refl
