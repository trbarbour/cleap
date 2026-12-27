{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29E, closed cases with numbers written by hand, and one wrong shortcut.
module CA29E.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA18H.Lists using (total)
open import CA24K.Controls using (same-number)
open import CA27F.Controls using (x ; h ; one-of ; two-of)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA28P.Three
open import CA29E.Short

private variable
  j : Nat

-- The seven numbers, the union, and how many of the seven were solved
seen : Block j → Block j → Block j → Numbers × (Nat × Nat)
seen a b c = short a b c , in-any-short a b c , solves (short a b c)

none x-true h-true unlike alike : Block 2
none   = two-of (h ≢ h ∷ [])
x-true = two-of (x is true ∷ [])
h-true = two-of (h is true ∷ [])
unlike = two-of (x ≢ h ∷ [])
alike  = two-of (x ≐ h ∷ [])

-- All images are equal: everything is solved.
equal-images : seen x-true x-true x-true ≡ (numbers 2 2 2 2 2 2 2 , 2 , 7)
equal-images = refl

-- All intersections are empty: the triple isn't solved.
all-apart : seen (two-of (x is true ∷ h is true ∷ [])) (two-of (x is true ∷ h is false ∷ [])) (two-of (x is false ∷ h is false ∷ [])) ≡ (numbers 1 1 1 0 0 0 0 , 3 , 6)
all-apart = refl

-- One empty block, at each place: one pair is left. Two or three empty blocks: none.
empty-blocks : (seen none x-true h-true ≡ (numbers 0 2 2 0 0 1 0 , 3 , 4)) × (seen x-true none h-true ≡ (numbers 2 0 2 0 1 0 0 , 3 , 4)) × (seen x-true h-true none ≡ (numbers 2 2 0 1 0 0 0 , 3 , 4))
             × (seen none x-true none ≡ (numbers 0 2 0 0 0 0 0 , 2 , 3)) × (seen none none none ≡ (numbers 0 0 0 0 0 0 0 , 0 , 3))
empty-blocks = refl , refl , refl , refl , refl

-- One empty pair, at each place, is enough to skip the triple.
one-pair-empty : (seen alike unlike x-true ≡ (numbers 2 2 2 0 1 1 0 , 4 , 6)) × (seen alike x-true unlike ≡ (numbers 2 2 2 1 0 1 0 , 4 , 6)) × (seen x-true alike unlike ≡ (numbers 2 2 2 1 1 0 0 , 4 , 6))
one-pair-empty = refl , refl , refl

-- CA28P's pairs that all share a tuple: the triple is empty, but only its own solution tells so.
pairwise : seen x-true h-true unlike ≡ (numbers 2 2 2 1 1 1 0 , 3 , 7)
pairwise = refl

-- All triples of CA28P's thirteen blocks, 2,197
wrong-count : Nat
wrong-count = total (λ a → total (λ b → total (λ c → one (same-number (in-any-short a b c) (in-any a b c))) small) small) small
  where
  one : Bool → Nat
  one true  = 0
  one false = 1

all-small : wrong-count ≡ 0
all-small = refl

------------------------------------------------------------------------
-- Wrong on purpose: if the first block shares nothing with the second, it is taken to share
-- nothing with the third either. That holds if the first block is empty.
skipped-too-much : Block j → Block j → Block j → Nat
skipped-too-much a b c = any-of (go (tuples (joint a b)))
  where
  go : Nat → Numbers
  go zero    = numbers (tuples a) (tuples b) (tuples c) 0 0 (tuples (joint b c)) 0
  go (suc _) = numbers-of a b c

not-skipped-too-much : skipped-too-much alike unlike x-true ≡ in-any alike unlike x-true → ⊥
not-skipped-too-much ()

skipped-neighbour : skipped-too-much none unlike x-true ≡ in-any none unlike x-true
skipped-neighbour = refl
