{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35E, closed cases with certificates written by hand: the brief's four conditions and their
-- neighbour, hidden names, certificates that must be refused, a search that stops early, and all short
-- lists of conditions on two names against a table of all rows.
module CA35E.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Brute using (every ; sift ; passes-all)
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection)
open import CA27F.Controls using (one-of ; atoms) renaming (x to v ; h to h)
open import CA27F.Union using (Block ; block ; joint ; tuples ; in-both)
open import CA35E.Cycle

------------------------------------------------------------------------
-- 1. x = 0, x = y, y = z and z = 1, in four blocks that show all three names

x y z : Var 3
x = inr (inr (inl tt))
y = inr (inl tt)
z = inl tt

three : Problem 3 → Block 3
three = block 3 (((tt , x) , y) , z)

x-is-0 x-is-y y-is-z z-is-1 z-is-0 : Block 3
x-is-0 = three (x is false ∷ [])
x-is-y = three (x ≐ y ∷ [])
y-is-z = three (y ≐ z ∷ [])
z-is-1 = three (z is true ∷ [])
z-is-0 = three (z is false ∷ [])

all-four : Block 3 → Block 3
all-four last = joint (joint (joint x-is-0 x-is-y) y-is-z) last

-- In one block: the places of the four conditions, in the order of the walk
in-one : (decide (three (x is false ∷ x ≐ y ∷ y ≐ z ∷ z is true ∷ [])) ≡ empty (0 ∷ 1 ∷ 2 ∷ 3 ∷ []))
       × (decide (three (x is false ∷ x ≐ y ∷ y ≐ z ∷ z is false ∷ [])) ≡ shows (((tt , false) , false) , false))
in-one = refl , refl

-- In four blocks: 13 conditions, of which 9 are equations between positions, 0 to 8. The walk takes the
-- four, 9 to 12, and five of the equations: one for x, two for y and two for z.
refused-membership : (decide (all-four z-is-1) ≡ empty (9 ∷ 8 ∷ 10 ∷ 7 ∷ 4 ∷ 11 ∷ 3 ∷ 0 ∷ 12 ∷ [])) × (refutes (all-four z-is-1) (9 ∷ 8 ∷ 10 ∷ 7 ∷ 4 ∷ 11 ∷ 3 ∷ 0 ∷ 12 ∷ []) ≡ true) × (tuples (all-four z-is-1) ≡ 0)
refused-membership = refl , refl , refl

permitted : (decide (all-four z-is-0) ≡ shows (((tt , false) , false) , false)) × (tuples (all-four z-is-0) ≡ 1)
permitted = refl , refl

-- The numbers of the four blocks, the six pairs and the four triples are the same for both last blocks.
-- So no rule that reads them can tell the two families apart.
proper : Block 3 → List Nat
proper d = map tuples (a ∷ b ∷ c ∷ d ∷ [])
        ++ map tuples (joint a b ∷ joint a c ∷ joint a d ∷ joint b c ∷ joint b d ∷ joint c d ∷ [])
        ++ map tuples (joint (joint a b) c ∷ joint (joint a b) d ∷ joint (joint a c) d ∷ joint (joint b c) d ∷ [])
  where
  a = x-is-0
  b = x-is-y
  c = y-is-z

same-proper : (proper z-is-1 ≡ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) × (proper z-is-0 ≡ proper z-is-1)
same-proper = refl , refl

------------------------------------------------------------------------
-- 2. Hidden names. Each block shows v and hides h.

-- h is 1 here and 0 there. These are two names, so both blocks show 0 and 1.
hidden-apart : (decide (joint (one-of (h is true ∷ [])) (one-of (h is false ∷ []))) ≡ shows (tt , false))
             × (decide (one-of (h is true ∷ h is false ∷ [])) ≡ empty (0 ∷ 1 ∷ []))
hidden-apart = refl , refl

-- With v tied to each of them the walk goes through both hidden names. It names the conditions by
-- their blocks: the equation of the one position, and two conditions of each block.
l r : Block 1
l = one-of (v ≐ h ∷ h is true ∷ [])
r = one-of (v ≐ h ∷ h is false ∷ [])

through-hidden : refutes (joint l r) (left l r 1 ∷ left l r 0 ∷ tie 0 ∷ right l r 0 ∷ right l r 1 ∷ []) ≡ true
through-hidden = refl

-- No constant is needed, and one condition can be enough.
no-constant : (decide (three (x ≢ y ∷ y ≢ z ∷ z ≢ x ∷ [])) ≡ empty (0 ∷ 1 ∷ 2 ∷ [])) × ((decide (three (x ≢ y ∷ y ≢ z ∷ z ≐ x ∷ [])) ≡ shows (((tt , false) , true) , false)) × (decide (three (y ≢ y ∷ [])) ≡ empty (0 ∷ [])))
no-constant = refl , refl , refl

-- Conditions that aren't on the cycle are left out, before it and on the way to it.
rest-left-out : (decide (three (y ≐ x ∷ x ≐ z ∷ y is true ∷ x is false ∷ [])) ≡ empty (2 ∷ 0 ∷ 3 ∷ [])) × (decide (three (x ≐ y ∷ y is true ∷ z ≐ x ∷ z ≢ x ∷ [])) ≡ empty (2 ∷ 3 ∷ []))
rest-left-out = refl , refl

------------------------------------------------------------------------
-- 3. Certificates that are refused, for the four conditions in one block

four : Problem 3
four = x is false ∷ x ≐ y ∷ y ≐ z ∷ z is true ∷ []

refused : (check four [] ≡ false)                                  -- nothing
        × ((check four (0 ∷ 1 ∷ 2 ∷ []) ≡ false)                  -- not closed
        × ((check four (0 ∷ 2 ∷ 1 ∷ 3 ∷ []) ≡ false)              -- not a walk
        × ((check four (0 ∷ 1 ∷ 2 ∷ 4 ∷ []) ≡ false)              -- no such place
        × ((check four (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) ≡ false)              -- closed, and all bits the same
        × (check (x is false ∷ x ≐ y ∷ y ≐ z ∷ z is false ∷ []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ false)))))    -- the neighbour's cycle
refused = refl , refl , refl , refl , refl , refl

-- It may begin anywhere and go either way, and a detour does no harm.
accepted : map (check four) ((0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ∷ (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) ∷ (2 ∷ 3 ∷ 0 ∷ 1 ∷ []) ∷ (0 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 3 ∷ []) ∷ []) ≡ true ∷ true ∷ true ∷ true ∷ []
accepted = refl

------------------------------------------------------------------------
-- 4. A search that reads only some conditions finds nothing here, and yet the block is empty.

stopped : (try 3 (three four) ≡ nothing) × ((tuples (three four) ≡ 0) × (try 4 (three four) ≡ just (0 ∷ 1 ∷ 2 ∷ 3 ∷ [])))
stopped = refl , refl , refl

Nothing-found-means-a-tuple : Set
Nothing-found-means-a-tuple = (k : Nat) (b : Block 3) → try k b ≡ nothing → tuples b ≡ 0 → ⊥
not-a-tuple : Nothing-found-means-a-tuple → ⊥
not-a-tuple f = f 3 (three four) refl refl

------------------------------------------------------------------------
-- 5. All lists of up to three of the 12 conditions on two names. A row that satisfies them is looked for in
-- the table of four. Counted: a verdict that is wrong, a certificate that the checker refuses, or one that
-- is longer than the names and the constant.

both-shown : Problem 2 → Block 2
both-shown = block 2 ((tt , v) , h)

lists : Nat → List (Problem 2)
lists zero    = [] ∷ []
lists (suc n) = each (lists n) (λ cs → map (_∷ cs) atoms)

wrong : Problem 2 → Nat
wrong cs = by (decide (both-shown cs)) (size (sift (passes-all 2 cs) (every 2)))
  where
  if : Bool → Nat
  if true  = 0
  if false = 1
  up-to-3 : Certificate → Bool
  up-to-3 (_ ∷ _ ∷ _ ∷ _ ∷ _) = false
  up-to-3 _                   = true
  by : Verdict 2 → Nat → Nat
  by (empty ns) zero    = if (check cs ns && up-to-3 ns)
  by (shows _)  (suc _) = 0
  by _          _       = 1

all-short : (map size (map lists (1 ∷ 2 ∷ 3 ∷ [])) ≡ 12 ∷ 144 ∷ 1728 ∷ []) × ((total wrong (lists 1) ≡ 0) × ((total wrong (lists 2) ≡ 0) × (total wrong (lists 3) ≡ 0)))
all-short = refl , refl , refl , refl
