{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, closed cases with results written by hand, and two wrong tests refuted.
module CA25R.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Runtime using (Tree ; Decisions ; ret ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; z ; row ; xyz ; three)
open import CA20C.Ends using (won)
open import CA21G.Controls using (wide ; drawn)
open import CA23E.Controls using (equal-returns ; repeats)
open import CA24Q.Controls using (xy ; second)
open import CA24Q.Refine using (refined ; keeps-interval ; inside)
open import CA25R.Decide
open import CA25R.Rank

private variable
  A : Set

-- The row that leaves, and whether the rows are in order
both-answers : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → Maybe (Nat × Nat) × Bool
both-answers m ws f g δ t off len = leaves m ws f g δ t off len , in-order m ws f g δ t off len

-- In one pass: a clean page, one kept by luck, and one that is scattered
in-one-pass : (judge 2 xy 0 1 [] second 0 4 ≡ (nothing , false)) × (judge 2 xy 0 1 [] second 1 2 ≡ (nothing , false)) × (judge 2 xy 0 1 [] second 0 2 ≡ (just (1 , 2) , true))
in-one-pass = refl , refl , refl

------------------------------------------------------------------------
-- 1. Two keys, and the tree draws the second one: 0, 1, 2, 3 go to 0, 2, 1, 3. The two
-- questions have four pairs of answers, and three are here.

-- Scattered, but in order
scattered : (new-positions 2 xy 0 1 [] second 0 2 ≡ 0 ∷ 2 ∷ []) × (both-answers 2 xy 0 1 [] second 0 2 ≡ (just (1 , 2) , true))
scattered = refl , refl

-- By luck: cut at both sides, and the same assignments in another order
lucky : (new-positions 2 xy 0 1 [] second 1 2 ≡ 2 ∷ 1 ∷ []) × (keeps-interval 2 xy 0 [] second 1 2 ≡ false) × (both-answers 2 xy 0 1 [] second 1 2 ≡ (nothing , false))
lucky = refl , refl , refl

-- Clean: the whole table
clean-page : (keeps-interval 2 xy 0 [] second 0 4 ≡ true) × (both-answers 2 xy 0 1 [] second 0 4 ≡ (nothing , false))
clean-page = refl , refl

-- One row. The second one is alone on another page now.
single : (both-answers 2 xy 0 1 [] second 0 1 ≡ (nothing , true)) × (both-answers 2 xy 0 1 [] second 1 1 ≡ (just (1 , 2) , true)) × (both-answers 2 xy 0 1 [] second 3 1 ≡ (nothing , true))
single = refl , refl , refl

-- No rows: length zero, also inside a halted end, and past the end
empty : (both-answers 2 xy 0 1 [] second 1 0 ≡ (nothing , true)) × (both-answers 2 xy 0 1 [] second 4 3 ≡ (nothing , true)) × (both-answers 2 xy 0 1 [] second 9 0 ≡ (nothing , true))
empty = refl , refl , refl

-- A page that crosses the end counts only the rows that exist.
clipped : (new-positions 2 xy 0 1 [] second 2 5 ≡ 1 ∷ 3 ∷ []) × (both-answers 2 xy 0 1 [] second 2 5 ≡ (just (2 , 1) , true)) × (both-answers 2 xy 0 1 [] second 3 5 ≡ (nothing , true))
        × (both-answers 2 xy 0 1 [] second 1 9 ≡ (nothing , false))
clipped = refl , refl , refl , refl

-- With no new units nothing moves, although the bounds are still not clean.
no-units : (keeps-interval 2 xy 0 [] second 1 2 ≡ false) × (both-answers 2 xy 0 0 [] second 1 2 ≡ (nothing , true))
no-units = refl , refl

------------------------------------------------------------------------
-- 2. Three keys, the last one drawn first: 0 to 7 go to 0, 4, 1, 5, 2, 6, 3, 7.

last-first : Tree Nat
last-first = choice z (ret 1) (ret 2)

all-eight : new-positions 3 xyz 0 1 [] last-first 0 8 ≡ 0 ∷ 4 ∷ 1 ∷ 5 ∷ 2 ∷ 6 ∷ 3 ∷ 7 ∷ []
all-eight = refl

-- The fourth pair of answers: scattered, and in another order
scattered-mixed : both-answers 3 xyz 0 1 [] last-first 0 3 ≡ (just (1 , 4) , false)
scattered-mixed = refl

-- Two halted ends, of which the page has one whole and half of the other
two-ends : (new-positions 3 xyz 1 1 [] (tree three) 2 6 ≡ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 5 ∷ 7 ∷ []) × (both-answers 3 xyz 1 1 [] (tree three) 2 6 ≡ (nothing , false))
         × (both-answers 3 xyz 1 1 [] (tree three) 2 4 ≡ (just (5 , 6) , true))
two-ends = refl , refl , refl

-- Routes and ends come with the positions.
with-ends : gone 3 xyz 1 1 [] equal-returns 3 2 ≡ (3 , row false true true , (x , false) ∷ [] , won 7) ∷ (4 , row true false false , (x , true) ∷ (z , false) ∷ [] , won 7) ∷ []
with-ends = refl

-- The request names x twice, and x was decided before.
repeated : both-answers 3 (x , x , z , tt) 0 1 [] repeats 1 2 ≡ (nothing , false)
repeated = refl
preset : both-answers 3 xyz 0 1 ((x , true) ∷ []) (tree three) 1 9 ≡ (nothing , false)
preset = refl

------------------------------------------------------------------------
-- 3. Wrong: look only where the first and the last row go.

last-of : Nat → List Nat → Nat
last-of j []       = j
last-of _ (j ∷ js) = last-of j js

ends-stay : (off len : Nat) → List Nat → Bool
ends-stay off len []       = true
ends-stay off len (j ∷ js) = inside off len j && inside off len (last-of j js)

is-nothing : Maybe A → Bool
is-nothing nothing  = true
is-nothing (just _) = false

Ends-right : Set
Ends-right = (off len : Nat) → ends-stay off len (new-positions 3 xyz 0 1 [] last-first off len) ≡ is-nothing (leaves 3 xyz 0 1 [] last-first off len)
not-ends : Ends-right → ⊥
not-ends h with h 0 3
... | ()

ends-neighbour : (ends-stay 0 2 (new-positions 3 xyz 0 1 [] last-first 0 2) ≡ false) × (is-nothing (leaves 3 xyz 0 1 [] last-first 0 2) ≡ false)
               × (ends-stay 0 8 (new-positions 3 xyz 0 1 [] last-first 0 8) ≡ true) × (is-nothing (leaves 3 xyz 0 1 [] last-first 0 8) ≡ true)
ends-neighbour = refl , refl , refl , refl

-- Wrong: ask only whether the rows are still in one piece, from the least to the largest.
least largest count : Nat → List Nat → Nat
least a []       = a
least a (j ∷ js) = least (pick (j < a)) js
  where
  pick : Bool → Nat
  pick true  = j
  pick false = a
largest a []       = a
largest a (j ∷ js) = largest (pick (a < j)) js
  where
  pick : Bool → Nat
  pick true  = j
  pick false = a
count a []       = a
count a (_ ∷ js) = count (suc a) js

one-piece : List Nat → Bool
one-piece []       = true
one-piece (j ∷ js) = (largest j js - least j js) == count 0 js

One-piece-right : Set
One-piece-right = (off len : Nat) → one-piece (new-positions 2 xy 0 1 [] second off len) ≡ is-nothing (leaves 2 xy 0 1 [] second off len)
not-one-piece : One-piece-right → ⊥
not-one-piece h with h 1 1
... | ()

one-piece-neighbour : (one-piece (new-positions 2 xy 0 1 [] second 0 2) ≡ false) × (one-piece (new-positions 2 xy 0 1 [] second 1 2) ≡ true)
one-piece-neighbour = refl , refl

------------------------------------------------------------------------
-- 4. The request leaves y out. The tree's draw takes the size that x needs, so no row is
-- found, where CA24Q's pass gives four. The theorems don't speak about such a request.

uncovered : (gone 1 (x , tt) 1 0 [] second 0 4 ≡ []) × (map fst (refined 1 (x , tt) 1 0 [] second 0 4) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 5. A request of 64 keys, computed inside Agda. The third page has 2^63 - 5 rows. Its
-- bounds are clean, and no row is looked at.

wide-pages : (leaves 64 (wide 64 0) 0 1 [] drawn 9223372036854775807 2 ≡ just (9223372036854775807 , 13835058055282163711))
           × (leaves 64 (wide 64 0) 1 1 [] drawn 9223372036854775807 1 ≡ leaves 64 (wide 64 0) 1 1 [] drawn 18446744073709551616 1)
           × (leaves 64 (wide 64 0) 1 1 [] drawn 5 9223372036854775803 ≡ nothing)
wide-pages = refl , refl , refl
