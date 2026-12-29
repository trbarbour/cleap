{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H, closed cases: every cut of a list with several rules; what a tree has after chunks that
-- move on, next to CA32H's; how many halves the window's numbers can hold; and a wrong half that is kept.
module CA33H.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA20C.Controls using (xyz)
open import CA25F.Select using (Won)
open import CA27P.Controls using (turns ; uneven)
open import CA27P.Merge using (weight ; going)
open import CA29G.Route using (solved)
open import CA31H.Chunks using (flat)
open import CA31H.Controls using (cut-asked ; every-cut ; mixed)
open import CA31T.Controls using (two-names)
open import CA31T.Index using (made)
open import CA32H.Controls using (everything)
open import CA32H.Levels
open import CA32H.Pages using (replies-from)
open import CA32H.Size
open import CA33H.Pages
open import CA33H.Policy

------------------------------------------------------------------------
-- 1. Each cut of the list gives the same, with 0, 1, 2 and 5 levels, and with these rules: how many
-- earlier chunks count, and how many numbers a half needs

rules : List (Nat × (Nat × Nat))
rules = (0 , 0 , 1) ∷ (1 , 0 , 2) ∷ (1 , 1 , 1) ∷ (2 , 1 , 2) ∷ (2 , 4 , 0) ∷ (5 , 2 , 1) ∷ []

all-cuts : map (λ (d , w , u) → map (λ cs → flat (replacing-pages 2 two-names [] 2 turns w u (made 2 two-names [] turns) (root 2 zero (solved 2 two-names [] 2 turns)) (no-levels d 2 zero (root 2 zero (solved 2 two-names [] 2 turns))) [] cs)) (every-cut mixed)) rules
           ≡ map (λ _ → map (cut-asked 2 two-names [] 2 turns) (every-cut mixed)) rules
all-cuts = refl

------------------------------------------------------------------------
-- 2. What a tree has. One block without conditions, and four keys, so 16 rows. The lists of numbers are
-- chunks, and only the last one counts besides the present one.

all-rows : Root {⊤} 4 zero
all-rows = root 4 zero everything

-- CA32H's tree, and the new one if a half needs `u` numbers
before now : (d u : Nat) → List (List Nat) → Tree {⊤} d 4 zero
before d u kss = go (no-levels d 4 zero all-rows) [] kss
  where
  go : Tree {⊤} d 4 zero → List Nat → List (List Nat) → Tree {⊤} d 4 zero
  go t js []         = t
  go t js (ks ∷ kss) = go (next-tree d 4 zero all-rows t (js ++ ks)) ks kss
now d u kss = go (no-levels d 4 zero all-rows) [] kss
  where
  go : Tree {⊤} d 4 zero → List Nat → List (List Nat) → Tree {⊤} d 4 zero
  go t js []         = t
  go t js (ks ∷ kss) = go (renewed-tree u d 4 zero all-rows t (js ++ ks)) ks kss

sizes : (d : Nat) → Tree {⊤} d 4 zero → Nat × (Nat × Nat)
sizes d t = measured halvings d 4 zero t , measured passed d 4 zero t , measured entries d 4 zero t

-- Rows 0 and 1, then 4 and 5, and then twice 14 and 15. CA32H's tree still has the ways to the first
-- ones, and two of its levels with both halves are there for them. The new tree only parts 14 from 15.
moving : List (List Nat)
moving = (0 ∷ 1 ∷ []) ∷ (4 ∷ 5 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ []

one-way : (sizes 2 (before 2 2 moving) ≡ (3 , 4 , 7)) × (sizes 2 (now 2 2 moving) ≡ (1 , 3 , 3))
one-way = refl , refl

-- One far row among close ones. If a half needs two numbers, it gets none.
one-far : List (List Nat)
one-far = (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 2 ∷ 3 ∷ 15 ∷ []) ∷ []

far-row : (sizes 2 (now 2 1 one-far) ≡ (2 , 4 , 5)) × (sizes 2 (now 2 2 one-far) ≡ (3 , 2 , 7))
far-row = refl , refl

-- Two distant pairs in turn: both ways stay.
in-turn : sizes 2 (now 2 2 ((0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ [])) ≡ sizes 2 (now 2 2 ((0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ []))
in-turn = refl

------------------------------------------------------------------------
-- 3. The limit by numbers is reached: 8 numbers, 2 for each half, so 4 ways and 3 levels with both halves.
-- With 1 for each half there are 8 ways and 7 such levels, though 4 levels would allow 15.

spread-out : List (List Nat)
spread-out = (0 ∷ 2 ∷ 4 ∷ 6 ∷ 8 ∷ 10 ∷ 12 ∷ 14 ∷ []) ∷ []

limit-reached : (measured halvings 4 4 zero (now 4 2 spread-out) ≡ 3) × (measured halvings 4 4 zero (now 4 1 spread-out) ≡ 7)
limit-reached = refl , refl

------------------------------------------------------------------------
-- 4. Wrong on purpose: the half that is used is dropped, and the blocks of the other one stay in its place.
-- Three keys, and row 1. The first key is false there.

uneven-rows : Root 3 zero
uneven-rows = root 3 zero (solved 3 xyz [] 3 uneven)

its-reply : Bool → List (Maybe (Won 3 Nat))
its-reply b = replies-from 3 xyz [] 3 uneven {d = 1} (made 3 xyz [] uneven) uneven-rows (pass (weight (going 0 tt false (snd uneven-rows))) false (end (going 0 tt b (snd uneven-rows)))) (1 ∷ [])

right-half : its-reply false ≡ cut-asked 3 xyz [] 3 uneven ((1 , []) ∷ [])
right-half = refl

-- The value of the first reply. The wrong tree finds no row at all.
value-of : List (Maybe (Won 3 Nat)) → Maybe Nat
value-of (just (_ , _ , v) ∷ _) = just v
value-of _                      = nothing

wrong-half : (value-of (its-reply false) ≡ just 2) × (value-of (its-reply true) ≡ nothing)
wrong-half = refl , refl
