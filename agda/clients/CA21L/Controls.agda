{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L, closed cases. The lists were written by hand.
module CA21L.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; find)
open import Kics.Types using (choiceᴺ)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune
open import CA18B.Hints using (size; key; unknown-of)
open import CA19F.Program
open import CA19F.Package using (Package; Route; hints-for; plain; route)
open import CA19F.Queries
open import CA19F.Controls using (the)
open import CA19G.Index
open import CA21L.Distinct
open import CA21L.Use

------------------------------------------------------------------------
-- 1. Lists of keys. Two are siblings, and one is the beginning of another.

p q r : ID
p = false ∷ []
q = true ∷ []
r = false ∷ true ∷ []

none-repeated : distinct-indexed (p ∷ q ∷ r ∷ []) ≡ p ∷ q ∷ r ∷ []
none-repeated = refl

-- The place where a key comes last is the one that counts, as in CA19F.
last-places : (distinct-indexed (p ∷ q ∷ p ∷ r ∷ q ∷ r ∷ []) ≡ p ∷ q ∷ r ∷ []) × (distinct-indexed (p ∷ q ∷ r ∷ p ∷ []) ≡ q ∷ r ∷ p ∷ [])
            × (distinct (p ∷ q ∷ r ∷ p ∷ []) ≡ q ∷ r ∷ p ∷ [])
last-places = refl , refl , refl

empty-key : distinct-indexed ([] ∷ p ∷ [] ∷ []) ≡ p ∷ [] ∷ []
empty-key = refl

-- So a position means the same unknown.
third : key (distinct-indexed (p ∷ q ∷ r ∷ p ∷ [])) (inr (inr (inl tt))) ≡ p
third = refl

------------------------------------------------------------------------
-- 2. What would be wrong. `gather-by` looks each key up under another name.

gather-by : (ID → ID) → List ID → Kept
gather-by f []       = kept [] none
gather-by f (i ∷ is) = step (gather-by f is)
  where
  step : Kept → Kept
  step (kept ks t) = by (find (f i) t)
    where
    by : List ⊤ → Kept
    by []      = kept (i ∷ ks) (insert (f i) tt t)
    by (_ ∷ _) = kept ks t

-- Without its last bit, a key is its sibling.
parent : ID → ID
parent []          = []
parent (_ ∷ [])    = []
parent (b ∷ c ∷ i) = b ∷ parent (c ∷ i)

siblings-merged : keys-kept (gather-by parent (p ∷ q ∷ r ∷ [])) ≡ q ∷ r ∷ []
siblings-merged = refl

-- The same keys, kept at their first places: another numbering
at-first-places : List ID → List ID
at-first-places is = back (distinct-indexed (back is []) ) []
  where
  back : List ID → List ID → List ID
  back []       js = js
  back (i ∷ is) js = back is (i ∷ js)

renumbered : (at-first-places (p ∷ q ∷ r ∷ p ∷ []) ≡ p ∷ q ∷ r ∷ [])
           × (unknown-of (at-first-places (p ∷ q ∷ r ∷ p ∷ [])) p ≡ just (inl tt)) × (unknown-of (distinct (p ∷ q ∷ r ∷ p ∷ [])) p ≡ just (inr (inr (inl tt))))
renumbered = refl , refl , refl

------------------------------------------------------------------------
-- 3. Queries

three : (a b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three a b c = ((tt , numᴸ a) , numᴸ b) , numᴸ c

-- In `bundle` the second draw depends on the first and repeats its keys.
bundle-at : (b t c : Nat) → Point
bundle-at b t c = at-test (Package.program (the bundle-offer tt)) [] (three b t c)

repeated : (size (keysᴱ (Point.scope (bundle-at 2 7 2)) (Point.numbers (bundle-at 2 7 2))) ≡ 9) × (size (keys-indexed (bundle-at 2 7 2)) ≡ 6)
repeated = refl , refl

bundle-pays : (ask-quick-indexed 99 6 bundle-offer [] (three 2 7 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
            × (ask-indexed 99 6 bundle-offer [] (three 2 7 2) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
bundle-pays = refl , refl

-- Refuted at the root, with fuel for all keys and with too little. Settling finds the rest.
refuted-at-once : (ask-quick-indexed 99 6 change-offer [] (three 9 4 2) ≡ ([] , it-is exhausted))
                × (ask-quick-indexed 99 5 change-offer [] (three 9 4 2) ≡ ([] , not-known))
                × (ask-indexed 99 5 change-offer [] (three 9 4 2) ≡ outcome [] cut)
refuted-at-once = refl , refl , refl

-- The ordinary route has no keys.
ordinary : (route area-offer [] (three 4 2 3) ≡ plain) × (ask-indexed 99 5 area-offer [] (three 4 2 3) ≡ outcome ((2 , 2) ∷ []) exhausted)
ordinary = refl , refl
