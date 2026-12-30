{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35G, closed cases. The blocks and terms are CA34G.Controls', also the ones where a term's own forest gives it a
-- lower limit that is lower than the shared forest's.
module CA35G.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (_is_ ; _≐_ ; _≢_ ; Var)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block)
open import CA29D.Controls using (x-true ; h-true)
open import CA29D.Forest using (Family)
open import CA30D.Controls using (four)
open import CA33G.Controls using (one-or-other ; by-first) renaming (first to first-bit)
open import CA33G.Sum using (Terms ; only ; ones ; map)
open import CA34G.Controls using (triangle)
open import CA34G.Forests using (lowest ; highest ; length ; known ; tested)
open import CA35G.Exact using (size)
open import CA35G.Refining renaming (ones to row-ones)

private variable
  j n : Nat

-- The lower limit after 0, 1, 2 and more triples, up to all
lows : Terms j → Family (Block j) n → List Nat
lows Ps as = go (size (ahead (begun Ps as))) (begun Ps as)
  where
  go : Nat → State _ → List Nat
  go zero    S = lowest (now (rows S)) ∷ []
  go (suc g) S = lowest (now (rows S)) ∷ go g (refine (mass-of Ps as) 1 S)

-- How many triples `opened` needs, and the upper limit, with CA30E's test for each term
before : Terms j → Family (Block j) n → Nat × (Nat × Bool)
before Ps as = spent (opened Ps as) , (highest (now (rows (begun Ps as))) , tested (length Ps) (λ ks → ks) (known Ps as))

-- The members of the triples, 0 for the newest, and how often each forest asks for them, the shared one first
place : Var n → Nat
place {n = suc n} (inl _) = 0
place {n = suc n} (inr a) = suc (place a)

triples-asked : Terms j → Family (Block j) n → List ((Nat × (Nat × Nat)) × List Nat)
triples-asked Ps as = map (λ i → (place (a (who i)) , (place (b (who i)) , place (c (who i)))) , uses i) (ahead (begun Ps as))

-- For each term at the end: the limit by the shared forest, by its own one, and the one that is kept
by-term : Terms j → Family (Block j) n → List (Nat × (Nat × Nat))
by-term Ps as = map (λ r → ((row-ones r + by-shared r) - twos r) , (((row-ones r + by-own r) - twos r) , bottom r)) (rows (refine (mass-of Ps as) (size (ahead (begun Ps as))) (begun Ps as)))

------------------------------------------------------------------------
-- 1. ONE TRIPLE FOR ALL. Three blocks have only one triple. All three forests ask for it, and it is solved once.

one-for-all : (triples-asked by-first triangle ≡ ((0 , (1 , 2)) , 1 ∷ 1 ∷ 1 ∷ []) ∷ []) × ((lows by-first triangle ≡ 3 ∷ 3 ∷ []) × (before by-first triangle ≡ (1 , (3 , true))))
one-for-all = refl , (refl , refl)

------------------------------------------------------------------------
-- 2. ONE MORE TRIPLE. The first two are asked for by all forests, the third by the shared one and the second term, and the last one by the first term only.
-- After three triples there is the shared limit, 3. The fourth raises it to 4, which is the mass and the upper limit.

turns : Family (Block 2) 4
turns = four (two-of (h is false ∷ [])) (two-of (x ≢ h ∷ [])) x-true h-true

one-more : (triples-asked one-or-other turns ≡ ((0 , (1 , 2)) , 1 ∷ 1 ∷ 1 ∷ []) ∷ ((0 , (1 , 3)) , 1 ∷ 1 ∷ 1 ∷ []) ∷ ((0 , (2 , 3)) , 1 ∷ 0 ∷ 1 ∷ []) ∷ ((1 , (2 , 3)) , 0 ∷ 1 ∷ []) ∷ [])
         × ((lows one-or-other turns ≡ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 4 ∷ []) × ((before one-or-other turns ≡ (3 , (4 , true))) × (by-term one-or-other turns ≡ (1 , (2 , 2)) ∷ (2 , (2 , 2)) ∷ [])))
one-more = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- 3. A FOREST THAT IS WORSE BELOW. The second term's own forest gives it 7, and the shared one 8. So 8 is kept, and the limit never falls.

worse-terms : Terms 2
worse-terms = only first-bit false (ones 2) ∷ ((tt , (1 , 1)) , (1 , 3)) ∷ []

worse-blocks : Family (Block 2) 6
worse-blocks = (four x-true (two-of (x ≐ h ∷ h is false ∷ [])) (two-of (x ≐ h ∷ x ≢ h ∷ [])) (two-of (x ≐ h ∷ [])) , two-of (h is false ∷ [])) , two-of (x ≢ h ∷ [])

never-falls : (lows worse-terms worse-blocks ≡ 7 ∷ 7 ∷ 8 ∷ 8 ∷ 8 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ 10 ∷ [])
            × ((before worse-terms worse-blocks ≡ (10 , (11 , true))) × (by-term worse-terms worse-blocks ≡ (2 , (2 , 2)) ∷ (8 , (7 , 8)) ∷ []))
never-falls = refl , (refl , refl)

------------------------------------------------------------------------
-- 4. A BUDGET that is larger than the agenda, and one in two parts

more-than-enough : refine (mass-of one-or-other turns) 9 (begun one-or-other turns) ≡ refine (mass-of one-or-other turns) 4 (begun one-or-other turns)
more-than-enough = refl

in-parts : refine (mass-of one-or-other turns) 3 (refine (mass-of one-or-other turns) 1 (begun one-or-other turns)) ≡ refine (mass-of one-or-other turns) 4 (begun one-or-other turns)
in-parts = refl

-- No terms, or no blocks: nothing to solve
empty : (lows [] triangle ≡ 0 ∷ []) × (lows one-or-other tt ≡ 0 ∷ [])
empty = refl , refl
