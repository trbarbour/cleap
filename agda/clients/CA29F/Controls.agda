{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29F, closed cases with weights written by hand, and what goes wrong. The names are CA24K's
-- a, b and c, of which c is the newest. A pair has the weight for `false` first.
module CA29F.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Enumerate using (listed)
open import CA13H.Language using (Val ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (start)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row)
open import CA24K.Controls using (a ; b ; c ; ⟪_,_⟫)
open import CA27E.Controls using (one ; only-a ; only-b)
open import CA27E.Extend using (rows-with)
open import CA29F.Exact
open import CA29F.Weights

pairs : Pair → Pair → Pair → Table 3
pairs p q r = ((tt , p) , q) , r

-- 1 and 2 for a, 3 and 4 for b, 5 and 6 for c
T : Table 3
T = pairs (1 , 2) (3 , 4) (5 , 6)

weighs : {j : Nat} → Selection 3 j → Problem 3 → Val j → Maybe Nat
weighs {j} s ds = tuple-weight 3 j s ds T

------------------------------------------------------------------------
-- 1. Fixed bits and hidden sums

-- a is selected: its weight times (3 + 4) and (5 + 6)
one-seen : (weighs only-a [] (one false) ≡ just 77) × (weighs only-a [] (one true) ≡ just 154) × (weighs {0} tt [] tt ≡ just 231)
one-seen = refl , refl , refl

-- A COMPLEMENTED OCCURRENCE. b is selected and is the opposite of a, whose pair counts: 2 or 1, times 11.
negated : (weighs only-b (a ≢ b ∷ []) (one false) ≡ just 22) × (weighs only-b (a ≢ b ∷ []) (one true) ≡ just 11)
        × (weighs only-b (a ≐ b ∷ []) (one false) ≡ just 11) × (weighs only-b (a ≐ b ∷ []) (one true) ≡ just 22)
negated = refl , refl , refl , refl

-- a name and its opposite, both selected: one class, one factor
with-opposite : weighs ⟪ a , b ⟫ (a ≢ b ∷ []) ((tt , false) , true) ≡ just 11
with-opposite = refl

-- A POSITION THAT IS SELECTED TWICE counts once: 4 * 3 * 11.
repeated : (weighs ⟪ b , b ⟫ [] ((tt , true) , true) ≡ just 132) × (weighs only-b [] (one true) ≡ just 132)
repeated = refl , refl

-- A class that the conditions decide has no weight. If they contradict each other, there is no answer.
decided : (weighs only-b (a is true ∷ []) (one true) ≡ just 44) × (weighs only-b (a is true ∷ a is false ∷ []) (one true) ≡ nothing)
decided = refl , refl

------------------------------------------------------------------------
-- 2. ZERO. A tuple that rows show may weigh nothing: by its own bit, or by a hidden class with two zeros.

never-a no-c only-c : Table 3
never-a = pairs (1 , 0) (3 , 4) (5 , 6)
no-c    = pairs (1 , 2) (3 , 4) (0 , 0)
only-c  = pairs (1 , 2) (3 , 4) (0 , 6)

zeros : (tuple-weight 3 1 only-a [] never-a (one true) ≡ just 0) × (tuple-weight 3 1 only-a [] never-a (one false) ≡ just 77)
      × (tuple-weight 3 1 only-a [] no-c (one false) ≡ just 0) × (tuple-weight 3 1 only-a [] only-c (one false) ≡ just 42)
zeros = refl , refl , refl , refl

rows-there : (rows-with 3 1 only-a [] (one true) ≡ []) → ⊥
rows-there ()

------------------------------------------------------------------------
-- 3. A TUPLE THAT NO ROW SHOWS. One name can't have two bits. The number is that of another tuple.

not-shown : (weighs ⟪ b , b ⟫ [] ((tt , true) , false) ≡ just 99) × (weighs ⟪ b , b ⟫ [] ((tt , false) , false) ≡ just 99)
not-shown = refl , refl

------------------------------------------------------------------------
-- 4. A CORRELATED WEIGHT: 1 if two free names are equal, else 0. No pairs give it.

if-equal : Bool → Bool → Nat
if-equal true  true  = 1
if-equal false false = 1
if-equal _     _     = 0

no-pairs : (W : Weights 2 (start 2)) → ((x y : Bool) → row-weight 2 (start 2) W (two-bits x y) ≡ if-equal x y) → ⊥
no-pairs W h with trans (sym (product (h false false) (h true true))) (trans (diagonals W) (product (h false true) (h true false)))
  where
  open import Kics.Bag using (sym ; trans)
  product : {k l m n : Nat} → k ≡ l → m ≡ n → k * m ≡ l * n
  product refl refl = refl
... | ()

-- The sums for each name alone don't show it: each bit has the sum 1, and the pairs (1 , 1) have the same proportions, but they
-- give 4 for all rows and not 2.
margins : (total (λ θ → if-equal (snd (fst θ)) (snd θ)) (listed 2 (start 2)) ≡ 2) × (whole 2 (start 2) (ones 2 (start 2)) ≡ 4)
margins = refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways

-- The weight of the tuple's bit, taken for the class's bit
by-shown : Bool → Nat
by-shown x = chosen (1 , 2) x * both (5 , 6)

-- The bits that are seen, without the hidden sums
only-fixed : (s : Selection 3 1) → Val 1 → Nat
only-fixed s v = fixed 3 1 (start 3) (as-row 3 1 s) (taken 3 (start 3) T) v

-- One factor for each coordinate
for-each-coordinate : Nat
for-each-coordinate = chosen (3 , 4) true * chosen (3 , 4) true * (both (1 , 2) * both (5 , 6))
