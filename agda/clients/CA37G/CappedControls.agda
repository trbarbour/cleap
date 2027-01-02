{-# OPTIONS --safe --cubical-compatible #-}

-- A user of CA37G.Capped: a count, its theorem, and closed cases beside the default with numbers written by hand.
module CA37G.CappedControls where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val ; _is_)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA35R.Controls using (in-a-ring)
open import CA37G.Capped
open import CA37G.CappedRight
open import CA37G.Controls using (Shown ; shown ; shown-by ; count)
import CA38R.First as Study

private variable
  j n : Nat

-- At least so many rows and at most so many, for a number of solves
between : Family (Block j) n → Nat → Nat × Nat
between as g = low T , high T
  where T = turns (g ∷ []) (capped as)

between-right : (as : Family (Block j) n) (g : Nat) (us : List (Val j)) → Lists (Some as) us → (fst (between as g) ≤ size us) × (size us ≤ snd (between as g))
between-right as g us U = capped-around as us U (g ∷ [])

with-cap : Family (Block j) n → List Nat → Shown
with-cap as gs = shown-by (turns gs (capped as))

-- CA37G's ring: four blocks of three bits, with 7 of the 8 rows. An unfinished count says at most 8, and not 16 or 14. The number needs all 11 solves in both.
ring : (between in-a-ring 5 ≡ (4 , 8))
     × ((with-cap in-a-ring [] ≡ shown 4 8 0 0) × (count in-a-ring [] ≡ shown 4 16 0 0))
     × ((with-cap in-a-ring (5 ∷ []) ≡ shown 4 8 0 5) × (count in-a-ring (5 ∷ []) ≡ shown 4 14 0 5))
     × ((with-cap in-a-ring (11 ∷ []) ≡ shown 7 7 0 11) × (count in-a-ring (11 ∷ []) ≡ shown 7 7 0 11))
ring = refl , (refl , refl) , (refl , refl) , (refl , refl)

-- One bit: a block without conditions, which shows both rows, and one for each row. The cap is met at once, and nothing is solved. From `unknown` all three
-- choices are solved that the walk meets, and one of them finds nothing.
one-bit : Family (Block 1) 3
one-bit = ((tt , says []) , says (inl tt is true ∷ [])) , says (inl tt is false ∷ [])
  where says = block 1 (tt , inl tt)

full : (with-cap one-bit (9 ∷ []) ≡ shown 2 2 0 0) × (count one-bit (9 ∷ []) ≡ shown 2 2 1 3)
full = refl , refl

-- No block at all
none : with-cap {j = 3} tt (9 ∷ []) ≡ shown 0 0 0 0
none = refl

-- This is the count that step CA38R compared and timed.
as-studied : (as : Family (Block j) n) → capped as ≡ Study.from-members Study.with-cap (members as)
as-studied as = refl
