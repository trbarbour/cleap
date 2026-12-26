{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O, closed cases, with the answers written by hand, and a report made twice.
module CA22O.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Route; hints-for; plain; route; tree) renaming (quick to quick′)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA20F.Controls using (four; two; wider-at; weighed-at)
open import CA22O.Search
open import CA22O.Use

each-way : {A : Set} → (Indexes → A) → List A
each-way f = f (indexes false false) ∷ f (indexes true false) ∷ f (indexes false true) ∷ f (indexes true true) ∷ []

all-are : {A : Set} → A → List A
all-are a = a ∷ a ∷ a ∷ a ∷ []

asked : Evidence → (m : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat) → List (List (Nat × Nat) × Verdict)
asked v m γ = each-way λ x → ask-quick-by 99 m x v wider-offer [] γ

-- 1. The kinds of evidence. The sum has six keys, and all draws together have nine.
wider-says : (asked none      6 (four 4 3 4 2) ≡ all-are ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown no-evidence))
           × (asked all-draws 6 (four 4 3 4 2) ≡ all-are ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown too-little-fuel))
           × (asked the-sum's 6 (four 4 3 4 2) ≡ all-are ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
wider-says = refl , refl , refl

-- A key that is met twenty-eight times, a cut behind the guard, and no package
others-say : (each-way (λ x → ask-quick-by 99 4 x the-sum's weighed-offer [] (two 4 11)) ≡ all-are ((2 , 9) ∷ [] , it-is exhausted))
           × (each-way (λ x → ask-quick-by 99 3 x the-sum's carried-offer [] (four 2 3 2 1)) ≡ all-are ((2 , 3) ∷ [] , it-is cut))
           × (each-way (λ x → ask-quick-by 99 5 x the-sum's area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) ≡ all-are ((2 , 2) ∷ [] , it-is exhausted))
others-say = refl , refl , refl

-- No keys at all, and a solver without a budget
small-says : (asked the-sum's 0 (four 0 0 0 0) ≡ all-are ((0 , 0) ∷ [] , it-is exhausted))
           × (each-way (λ x → ask-quick-by 0 6 x the-sum's wider-offer [] (four 4 3 4 2)) ≡ all-are ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
small-says = refl , refl

-- 2. CA19F and CA20F don't know the same. With fuel 6 CA19F counts nine keys.
landed-says : quick′ 99 6 (route wider-offer [] (four 4 3 4 2)) (tree wider-offer [] (four 4 3 4 2)) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , not-known)
landed-says = refl

from-told : Told → Verdict
from-told (it-is s) = it-is s
from-told not-known = unknown too-little-fuel

-- 3. The report made once for each part, on purpose. A proof can't tell; a count can.
answers-in : {n : Nat} → Made n (Nat × Nat) → List (Nat × Nat)
answers-in (made xs _ _) = xs

module _ (k m : Nat) (x : Indexes) (v : Evidence) where

  twice-with : Nat → Point → List ID → List (Nat × Nat) × Verdict
  twice-with t P ks = answers-in (made-on k m (solver x) ks t P) , snd (told (counted (gathering x) v P ks) (made-on k m (solver x) ks t P))

  quick-twice : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-twice (hints-for t P) T = twice-with t P (sum-keys (gathering x) P)
  quick-twice plain           T = quick-by k m x v plain T

  twice-same : (r : Route) (T : Tree (Nat × Nat)) → quick-twice r T ≡ quick-by k m x v r T
  twice-same plain           T = refl
  twice-same (hints-for t P) T = by (counted (gathering x) v P (sum-keys (gathering x) P)) (made-on k m (solver x) (sum-keys (gathering x) P) t P)
    where
    by : {n : Nat} (js : Priced) (R : Made n (Nat × Nat)) → (answers-in R , snd (told js R)) ≡ told js R
    by js (made _ _ _) = refl
