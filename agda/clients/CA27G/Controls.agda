{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27G, closed cases with results written by hand, and two wrong uses refuted.
module CA27G.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; mixed ; again)
open import CA21G.Controls using (wide)
open import CA22G.Exact using (mapped)
open import CA24L.Controls using (xy ; second-first ; first-only)
open import CA25F.Controls using (gaps ; crossed-wide)
open import CA25F.Select using (Won ; selected ; won-paths)
open import CA27G.Index

private variable
  A : Set

value : {m : Nat} → Maybe (Won m A) → Maybe A
value = mapped (λ s → snd (snd s))

-- The results at these numbers, asked one after the other
results : (m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → List (Maybe A)
results m ws f δ t ks = map value (answers (opened m ws f δ t) ks)

-- What is held after them
holding : (m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → Amount
holding m ws f δ t ks = held-by (after ks (opened m ws f δ t))

------------------------------------------------------------------------
-- 1. CA25F's example. After x the sides draw y and z in opposite orders, and two rows fail.

in-order : results 3 xyz 3 [] gaps (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ []) ≡ just 0 ∷ just 2 ∷ just 2 ∷ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ []
in-order = refl

-- Backwards, the same number twice, one far past the end, and then a good one
any-order : results 3 xyz 3 [] gaps (5 ∷ 3 ∷ 3 ∷ 1000 ∷ 0 ∷ 4 ∷ 3 ∷ []) ≡ just 7 ∷ just 5 ∷ just 5 ∷ nothing ∷ just 0 ∷ just 6 ∷ just 5 ∷ []
any-order = refl

-- The row and the route of number 3, z before y, after others
whole : fst (ask (after (0 ∷ 5 ∷ 9 ∷ []) (opened 3 xyz 3 [] gaps)) 3) ≡ just (row true false true , (x , true) ∷ (z , true) ∷ (y , false) ∷ [] , 5)
whole = refl

-- At first the five successful paths, in one cell. Number 0 reads three places. Beside them
-- wait: all five paths for x true, two for y true, and one for z true. The row's own path is
-- the fourth cell. The same number again adds nothing, and the next one reads one place more.
grows : (holding 3 xyz 3 [] gaps [] ≡ amount 0 1 5)
      × (holding 3 xyz 3 [] gaps (0 ∷ []) ≡ amount 3 4 9)
      × (holding 3 xyz 3 [] gaps (0 ∷ 0 ∷ 0 ∷ []) ≡ amount 3 4 9)
      × (holding 3 xyz 3 [] gaps (0 ∷ 1 ∷ []) ≡ amount 4 4 8)
grows = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Repeated keys, decided keys, little fuel, no success, and no coverage

-- y is requested twice, and nothing below its first place says which bit it had.
repeated : map (mapped fst) (answers (opened 3 (y , x , y , tt) 1 [] (tree again)) (3 ∷ 0 ∷ 2 ∷ 1 ∷ 4 ∷ []))
         ≡ just (row true true true) ∷ just (row false false false) ∷ just (row true false true) ∷ just (row false true false) ∷ nothing ∷ []
repeated = refl

-- No path drew y: one place, for both of its bits
shared-place : holding 3 (y , x , y , tt) 1 [] (tree again) (3 ∷ 0 ∷ 2 ∷ 1 ∷ 4 ∷ []) ≡ amount 2 2 2
shared-place = refl

preset : results 3 xyz 2 ((x , true) ∷ []) gaps (3 ∷ 2 ∷ 0 ∷ 1 ∷ []) ≡ nothing ∷ just 7 ∷ just 5 ∷ just 6 ∷ []
preset = refl

stopped : (results 3 xyz 2 [] gaps (2 ∷ 1 ∷ 0 ∷ []) ≡ nothing ∷ just 2 ∷ just 2 ∷ []) × (results 3 xyz 2 [] (tree mixed) (1 ∷ 2 ∷ 0 ∷ []) ≡ just 2 ∷ nothing ∷ just 2 ∷ [])
stopped = refl , refl

none-won : results {A = Nat} 2 xy 1 [] (choice x fail fail) (0 ∷ 7 ∷ 0 ∷ []) ≡ nothing ∷ nothing ∷ nothing ∷ []
none-won = refl

-- The request leaves y out. Each row is there twice, as in CA25F.
uncovered : results 1 (x , tt) 1 [] second-first (4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []) ≡ nothing ∷ just 2 ∷ just 1 ∷ just 2 ∷ just 1 ∷ []
uncovered = refl

------------------------------------------------------------------------
-- 3. Requests of 64 keys. Without a draw there is one place for each key, however far apart
-- the numbers are.

far : List Nat
far = 18446744073709551615 ∷ 0 ∷ 9223372036854775808 ∷ 12297829382473034410 ∷ 18446744073709551616 ∷ []

one-line : (results 64 (wide 64 0) 0 [] (ret 7) far ≡ just 7 ∷ just 7 ∷ just 7 ∷ just 7 ∷ nothing ∷ [])
         × (holding 64 (wide 64 0) 0 [] (ret 7) (0 ∷ []) ≡ amount 64 1 1) × (holding 64 (wide 64 0) 0 [] (ret 7) far ≡ amount 64 1 1)
one-line = refl , refl , refl

-- CA25F's wide example. The first and the last key are drawn, the last one first.
two-lines : (results 64 (wide 64 0) 2 [] crossed-wide (13835058055282163711 ∷ 4611686018427387903 ∷ 4611686018427387905 ∷ 13835058055282163712 ∷ 4611686018427387904 ∷ [])
              ≡ just 3 ∷ just 0 ∷ just 3 ∷ nothing ∷ just 1 ∷ [])
          × (holding 64 (wide 64 0) 2 [] crossed-wide (0 ∷ []) ≡ amount 64 3 5)
          × (holding 64 (wide 64 0) 2 [] crossed-wide (13835058055282163711 ∷ 4611686018427387903 ∷ 4611686018427387905 ∷ 13835058055282163712 ∷ 4611686018427387904 ∷ []) ≡ amount 127 4 4)
two-lines = refl , refl , refl

------------------------------------------------------------------------
-- 4. Wrong: one index below both bits of every key, also of a drawn one. Two keys are enough.

shared-answer : Tree Nat → Nat → Maybe (Won 2 Nat)
shared-answer t k = fst (at-place 1 (true , tt) [] x (y , tt) (shared 1 (true , tt) (halved (won-paths 2 xy 1 [] t))) k)

Always-shared-right : Set
Always-shared-right = (t : Tree Nat) (k : Nat) → shared-answer t k ≡ selected 2 xy 1 [] t k
not-always-shared : Always-shared-right → ⊥
not-always-shared h with h first-only 1
... | ()

-- It is right if the first key isn't drawn.
always-shared-neighbour : (shared-answer second-first 1 ≡ selected 2 xy 1 [] second-first 1) × (shared-answer second-first 2 ≡ selected 2 xy 1 [] second-first 2)
always-shared-neighbour = refl , refl

-- Wrong: go on with the index when there is more fuel. It belongs to the search that made it.
second-late : Tree Nat
second-late = choice x (ret 1) (choice y (ret 2) (ret 3))

stale : Nat → Maybe (Won 2 Nat)
stale k = fst (ask (after (0 ∷ []) (opened 2 xy 1 [] second-late)) k)

Stale-right : Set
Stale-right = (f k : Nat) → stale k ≡ selected 2 xy f [] second-late k
not-stale : Stale-right → ⊥
not-stale h with h 2 2
... | ()

stale-neighbour : (stale 2 ≡ selected 2 xy 1 [] second-late 2) × (stale 1 ≡ selected 2 xy 2 [] second-late 1)
stale-neighbour = refl , refl
