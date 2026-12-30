{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N, closed cases, each computed by Agda: a key written by hand, places that only the ends of words tell apart, the
-- order of first times with misses, keys that begin one another, and CA34T's texts, also with a place that has two numbers.
module CA35N.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; sameID)
open import CA11C.Compressed using (leaf)
open import CA14C.Program using (map)
open import CA22B.Text using (write)
open import CA31I.Place using (Place ; place)
open import CA32I.Codec using (put)
open import CA32I.Saved using (code ; meaning)
open import CA32T.Controls using (across ; one-first)
open import CA33T.Many using (rule)
open import CA34T.Controls using (numbers ; by-hand ; more-keys ; rules)
open import CA34T.Once using (Reference ; encode ; same-place)
open import CA35N.Indexed

------------------------------------------------------------------------
-- 1. Keys

private
  o i : Bool
  o = false
  i = true

Spot : Set
Spot = Place 0 [] (meaning across)

-- The row 1 0, and one choice: `true` at the name 0 1. The words are 1 0, then 1, then 0 1.
one-choice : Spot
one-choice = place ((o ∷ i ∷ [] , i) ∷ []) (i ∷ o ∷ [])

by-its-words : key one-choice ≡ (i ∷ i ∷ i ∷ o ∷ o ∷ []) ++ (i ∷ i ∷ o ∷ []) ++ (i ∷ o ∷ i ∷ i ∷ o ∷ [])
by-its-words = refl

-- Without the ends of words, the two of each pair would have one key: a bit of the row or a choice, and names cut in two ways.
a-row a-sign cut-here cut-there : Spot
a-row     = place [] (i ∷ i ∷ [])
a-sign    = place (([] , i) ∷ []) (i ∷ [])
cut-here  = place ((o ∷ [] , i) ∷ (i ∷ i ∷ [] , i) ∷ []) []
cut-there = place ((o ∷ i ∷ [] , i) ∷ (i ∷ [] , i) ∷ []) []

told-apart : map (λ xy → sameID (key (fst xy)) (key (snd xy)) , same-place (fst xy) (snd xy)) ((a-row , a-sign) ∷ (cut-here , cut-there) ∷ (cut-here , cut-here) ∷ [])
           ≡ (o , o) ∷ (o , o) ∷ (i , i) ∷ []
told-apart = refl

------------------------------------------------------------------------
-- 2. The pass, with keys as places. Each key here begins the next one, or is the empty one.

pass-of : List (Maybe ID) → List ID × List Reference
pass-of = pass (λ k → k) 0 leaf

short long longer : ID
short  = i ∷ []
long   = i ∷ o ∷ []
longer = i ∷ o ∷ i ∷ []

-- The longest first, then its beginnings. Misses in front, between and behind take no number.
first-times : pass-of (nothing ∷ just longer ∷ just short ∷ nothing ∷ just longer ∷ just [] ∷ just long ∷ just short ∷ just [] ∷ nothing ∷ [])
            ≡ ((longer ∷ short ∷ [] ∷ long ∷ []) , (nothing ∷ just 0 ∷ just 1 ∷ nothing ∷ just 0 ∷ just 2 ∷ just 3 ∷ just 1 ∷ just 2 ∷ nothing ∷ []))
first-times = refl

-- The same three in the other order
other-way : pass-of (just short ∷ just long ∷ just longer ∷ just short ∷ []) ≡ ((short ∷ long ∷ longer ∷ []) , (just 0 ∷ just 1 ∷ just 2 ∷ just 0 ∷ []))
other-way = refl

nothing-met : (pass-of [] ≡ ([] , [])) × (pass-of (nothing ∷ nothing ∷ []) ≡ ([] , nothing ∷ nothing ∷ []))
nothing-met = refl , refl

------------------------------------------------------------------------
-- 3. CA34T's texts, as they were written there by hand

opaque
  unfolding encode

  as-by-hand : map (λ r → write-indexed across 2 [] 2 (snd one-first) r numbers) rules ≡ map (λ _ → write by-hand) rules
  as-by-hand = refl

  -- Rows 5 and 1 differ only in a key that the block doesn't ask for. They have one place. 9 has no row.
  two-ranks : write-indexed across 2 [] 3 more-keys (rule 2 3 2 1) (9 ∷ 5 ∷ 1 ∷ 5 ∷ [])
            ≡ write (3 ∷ (put code across [] ++ 2 ∷ 0 ∷ 1 ∷ (0 ∷ 2 ∷ 0 ∷ 1 ∷ []) ++ 4 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []))
  two-ranks = refl
