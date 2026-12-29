{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T, closed cases: rows by number with a repeat and misses, their places and what comes back, the same text for
-- several rules and cuts, no row at all, and a wrong reading of the places.
module CA33T.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA22B.Text using (Symbol)
open import CA32T.Controls using (across ; one-first)
open import CA32T.Reader using (fresh)
open import CA33I.Controls using (rests)
open import CA33I.Together using (text-of-rows)
open import CA33T.Many
open import CA33T.Right using (entry)

------------------------------------------------------------------------
-- 1. Four rows, and numbers with a repeat. 4 and 9 have no row. The keys are in the other order than the plan's.

numbers : List Nat
numbers = 9 ∷ 1 ∷ 4 ∷ 3 ∷ 1 ∷ []

asked : Rule → List Nat → Written
asked = write-rows across 2 [] 2 (snd one-first)

-- Which place each number has. A miss takes none.
where-they-are : places (asked (rule 2 3 2 1) numbers) ≡ nothing ∷ just 0 ∷ nothing ∷ just 1 ∷ just 2 ∷ []
where-they-are = refl

-- What comes back: row 1 and what is behind it, row 3 at the end, and row 1 again
come-back : rests across 2 [] (text (asked (rule 2 3 2 1) numbers))
          ≡ inr (just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ [])
come-back = refl

-- Rules: no level, one that keeps nothing, all in one chunk, one number in each, and a window of all.
rules : List Rule
rules = rule 0 0 0 0 ∷ rule 2 0 9 1 ∷ rule 1 1 1 9 ∷ rule 5 9 1 0 ∷ rule 2 1 0 2 ∷ []

same-for-all : map (λ r → asked r numbers) rules ≡ map (λ _ → written (text-of-rows across 2 [] (fresh across 2 [] 2 (snd one-first) 2) 1 numbers) (nothing ∷ just 0 ∷ nothing ∷ just 1 ∷ just 2 ∷ [])) rules
same-for-all = refl

-- Without a row there is only the header, and the same if nothing is asked.
nothing-there : (asked (rule 2 1 1 1) (4 ∷ 9 ∷ []) ≡ written (text (asked (rule 0 0 0 0) [])) (nothing ∷ nothing ∷ [])) × (rests across 2 [] (text (asked (rule 2 1 1 1) (4 ∷ 9 ∷ []))) ≡ inr [])
nothing-there = refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose: the position among the numbers, taken as the place in the text. After a miss it is another row's.

opened-rows : List (Maybe (List (List Bool)))
opened-rows = by (rests across 2 [] (text (asked (rule 2 3 2 1) numbers)))
  where
  by : _ ⊎ List (Maybe (List (List Bool))) → List (Maybe (List (List Bool)))
  by (inl _)  = []
  by (inr hs) = hs

-- The second number is 1, its position is 1 and its place 0. At place 1 stands row 3.
by-position : (entry opened-rows 0 ≡ just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])) × (entry opened-rows 1 ≡ just ((true ∷ true ∷ []) ∷ []))
by-position = refl , refl
