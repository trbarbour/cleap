{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, closed cases with numbers written by hand: both limits, the solves of two members, the known answers that were used, and how many of the solves
-- found nothing. Blocks are named by their places, the oldest one 0. All take well under a second.
module CA38H.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA35E.Controls using (x ; y ; z) renaming (three to cube)
open import CA37G.Packed using (high ; unknown)
open import CA38G.OfBlocks using (module T)
open import CA38H.OfBlocks
open import CA38H.Skip using (module Skip)
open import CA38H.View

private variable
  j n : Nat

record Shown : Set where
  constructor shown
  field
    from to solves used found-none : Nat

-- No limits are known before. Each turn has its credit for solves and for known answers.
with-view : View n → Family (Block j) n → List (Nat × Nat) → Shown
with-view V as gs = by (counting V gs 0 (high (unknown as)) as)
  where
  by : Run.Skipping V → Shown
  by S = shown (T.low C) (T.high C) (T.paid C) (Skip.Skipping.skipped S) (T.empty C)
    where C = Skip.Skipping.count S

told : List Answer → Family (Block j) n → List (Nat × Nat) → Shown
told es = with-view (from-answers es)

plenty : List (Nat × Nat)
plenty = (99 , 99) ∷ []

------------------------------------------------------------------------
-- 1. Four blocks that share nothing, two in two: x and y are fixed in each. Everything is known, and nothing is solved.

corners : Family (Block 3) 4
corners = (((tt , cube (x is false ∷ y is false ∷ [])) , cube (x is false ∷ y is true ∷ [])) , cube (x is true ∷ y is false ∷ [])) , cube (x is true ∷ y is true ∷ [])

all-pairs : List Answer
all-pairs = (two 0 1 , 0) ∷ (two 0 2 , 0) ∷ (two 0 3 , 0) ∷ (two 1 2 , 0) ∷ (two 1 3 , 0) ∷ (two 2 3 , 0) ∷ []

dense : (told [] corners plenty ≡ shown 8 8 6 0 6) × (told all-pairs corners plenty ≡ shown 8 8 0 6 0)
dense = refl , refl

-- The second credit is needed for it, the first one isn't.
credits : (told all-pairs corners ((0 , 6) ∷ []) ≡ shown 8 8 0 6 0) × (told all-pairs corners ((99 , 0) ∷ []) ≡ shown 2 8 0 0 0)
credits = refl , refl

-- In parts
in-parts : told all-pairs corners ((0 , 2) ∷ (5 , 3) ∷ (0 , 1) ∷ []) ≡ shown 8 8 0 6 0
in-parts = refl

------------------------------------------------------------------------
-- 2. One pair that shares nothing, x = 0 and x = 1, and two blocks that share something with all. The count meets the pair three times: inside the newest
-- block, inside the second newest one, and alone. So one known 0 saves three solves. Nothing else is saved.

one-apart : Family (Block 3) 4
one-apart = (((tt , cube (x is false ∷ [])) , cube (x is true ∷ [])) , cube (y is true ∷ [])) , cube (z is true ∷ [])

few-zeros : (told [] one-apart plenty ≡ shown 8 8 10 0 3) × (told ((two 0 1 , 0) ∷ []) one-apart plenty ≡ shown 8 8 7 3 0)
few-zeros = refl , refl

-- The pair may be named in both orders, and more than once.
either-order : (told ((two 1 0 , 0) ∷ []) one-apart plenty ≡ shown 8 8 7 3 0) × (told ((two 0 1 , 0) ∷ (two 1 0 , 0) ∷ []) one-apart plenty ≡ shown 8 8 7 3 0)
either-order = refl , refl

-- The same blocks in another order: now the pair is the newest and the oldest one, and it is met once.
other-place : Family (Block 3) 4
other-place = (((tt , cube (x is false ∷ [])) , cube (y is true ∷ [])) , cube (z is true ∷ [])) , cube (x is true ∷ [])

other-places : (told [] other-place plenty ≡ shown 8 8 8 0 1) × (told ((two 0 3 , 0) ∷ []) other-place plenty ≡ shown 8 8 7 1 0)
other-places = refl , refl

------------------------------------------------------------------------
-- 3. What says nothing: no entry, an entry for other blocks, a positive answer, and a block that isn't there

silent : (told ((two 0 1 , 0) ∷ []) corners plenty ≡ shown 8 8 5 1 5) × ((told ((two 0 1 , 4) ∷ []) one-apart plenty ≡ shown 8 8 10 0 3) ×
         (told ((two 0 7 , 0) ∷ []) one-apart plenty ≡ shown 8 8 10 0 3))
silent = refl , (refl , refl)

-- Two answers for the same blocks: if one of them is positive, the 0 isn't used, in whatever order they come and the blocks are named.
conflicts : (told ((two 0 1 , 0) ∷ (two 1 0 , 4) ∷ []) one-apart plenty ≡ shown 8 8 10 0 3) × (told ((two 1 0 , 4) ∷ (two 0 1 , 0) ∷ []) one-apart plenty ≡ shown 8 8 10 0 3)
conflicts = refl , refl

-- A 0 that is false isn't found out. y = 1 and z = 1 show 6 tuples together, and not 8. So the theorems ask for a view that is right.
false-zero : told ((two 0 1 , 0) ∷ []) ((tt , cube (y is true ∷ [])) , cube (z is true ∷ [])) plenty ≡ shown 8 8 0 1 0
false-zero = refl

------------------------------------------------------------------------
-- 4. Three blocks that share something two in two, but not all three: x = y, y = z, and x isn't z. A known triple is used inside the newest block, in any order
-- of its names. A positive answer for a triple says nothing, and neither does it deny an answer for a pair in it.

no-triple : Family (Block 3) 3
no-triple = ((tt , cube (x ≐ y ∷ [])) , cube (y ≐ z ∷ [])) , cube (x ≢ z ∷ [])

without-it : told [] no-triple plenty ≡ shown 6 6 4 0 1
without-it = refl

all-orders : ((told ((three 0 1 2 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0) × ((told ((three 0 2 1 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0) ×
             (told ((three 1 0 2 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0))) × ((told ((three 1 2 0 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0) ×
             ((told ((three 2 0 1 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0) × (told ((three 2 1 0 , 0) ∷ []) no-triple plenty ≡ shown 6 6 3 1 0)))
all-orders = (refl , (refl , refl)) , (refl , (refl , refl))

triple-conflicts : (told ((three 0 1 2 , 0) ∷ (three 2 0 1 , 1) ∷ []) no-triple plenty ≡ shown 6 6 4 0 1) × (told ((three 0 1 2 , 3) ∷ (two 0 1 , 0) ∷ []) one-apart plenty ≡ shown 8 8 7 3 0)
triple-conflicts = refl , refl
