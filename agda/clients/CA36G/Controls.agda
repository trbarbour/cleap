{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36G, closed cases. Two bits, x and h, and CA35G.Controls' blocks and terms where they show something. Each case gives the lower limit after
-- 0, 1, 2 and more triples, first with CA35G's agenda and then with the sparse one. They take well under a second.
module CA36G.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; Var)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block)
open import CA29D.Controls using (x-true)
open import CA29D.Forest using (Family)
open import CA30D.Controls using (four)
open import CA33G.Controls using (one-or-other)
open import CA33G.Sum using (Terms)
open import CA34G.Forests using (lowest ; known)
open import CA35G.Controls using (lows ; turns ; worse-terms ; worse-blocks)
open import CA35G.Exact using (size)
open import CA35G.Refining
open import CA36G.Exact using (kept-in)
open import CA36G.Sparse

private variable
  j n : Nat

sparse-lows : Terms j → Family (Block j) n → List Nat
sparse-lows Ps as = go (size (ahead (started Ps as))) (started Ps as)
  where
  go : Nat → State _ → List Nat
  go zero    S = lowest (now (rows S)) ∷ []
  go (suc g) S = lowest (now (rows S)) ∷ go g (refine (mass-of Ps as) 1 S)

-- Of the first g triples of CA35G's agenda, how many can have a mass
paid-of : Terms j → Family (Block j) n → Nat → Nat
paid-of Ps as g = kept-in (known Ps as) g (ahead (begun Ps as))

------------------------------------------------------------------------
-- 1. NOTHING TO SAVE. Four blocks without a condition: every two share tuples, and so all triples are kept.

whole : Family (Block 2) 4
whole = four (two-of []) (two-of []) (two-of []) (two-of [])

dense : (lows one-or-other whole ≡ sparse-lows one-or-other whole) × (size (ahead (started one-or-other whole)) ≡ 3)
dense = refl , refl

------------------------------------------------------------------------
-- 2. NO TRIPLE IS OF USE. x is false in two blocks and true in the other two. The forests ask for two triples, and each has blocks from both sides.
-- The limit is right before any of them.

sides : Family (Block 2) 4
sides = four (two-of (x is false ∷ [])) (two-of (x is false ∷ h is false ∷ [])) x-true (two-of (x is true ∷ h is false ∷ []))

none-of-use : (lows one-or-other sides ≡ 4 ∷ 4 ∷ 4 ∷ []) × (sparse-lows one-or-other sides ≡ 4 ∷ [])
none-of-use = refl , refl

------------------------------------------------------------------------
-- 3. THE LAST ONE RAISES THE LIMIT. CA35G asks for eight triples here, and the seventh brings the limit to 4. Three of them can have a mass, and the
-- third of these brings it to 4. So the first two don't suffice.

last-one : Family (Block 2) 5
last-one = turns , two-of (x is false ∷ [])

last-raises : (lows one-or-other last-one ≡ 2 ∷ 2 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 4 ∷ 4 ∷ []) × ((sparse-lows one-or-other last-one ≡ 2 ∷ 3 ∷ 3 ∷ 4 ∷ [])
            × (paid-of one-or-other last-one 7 ≡ 3))
last-raises = refl , (refl , refl)

-- CA35G's own cases: four and fourteen triples, and two and three that can have a mass
before-too : (sparse-lows one-or-other turns ≡ 3 ∷ 3 ∷ 4 ∷ []) × (sparse-lows worse-terms worse-blocks ≡ 7 ∷ 8 ∷ 8 ∷ 10 ∷ [])
before-too = refl , refl

------------------------------------------------------------------------
-- 4. A PAIR COUNTS IN ALL TERMS TOGETHER. If it has a mass in only one of two terms, it isn't empty.

in-one-term : (no-mass (0 ∷ 2 ∷ []) ≡ false) × (no-mass (0 ∷ 0 ∷ []) ≡ true)
in-one-term = refl , refl

-- No terms, or no blocks
empty : (sparse-lows [] turns ≡ 0 ∷ []) × (sparse-lows one-or-other tt ≡ 0 ∷ [])
empty = refl , refl
