{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, closed cases with numbers written by hand. Nothing counts before this client: only the single blocks are known, and the limits are 0 and
-- their sum. Each case tells the limits, how many tuples five were found to share, how many pairs and triples were paid, how many fours, and what the
-- direct count knows of each region.
module CA37R.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; fresh)
open import CA32D.Many using (if-gaining)
open import CA33D.Classes using (all-singles)
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points)
open import CA36F.Batch using (by-frequency)
open import CA36R.Controls using (from-nothing)
open import CA36R.Client using (State ; ledger ; answers ; limits ; paid)
open import CA37E.Chain using (chain)
open import CA37F.Anchor using (Found ; shares)
open import CA37F.Controls using (two-are-enough ; three-are-needed)
import CA37G.Packed as D
open import CA37G.Packed using (low ; high)
open import CA37R.Client
open import CA37R.Parts using (Part ; shut ; going ; whole ; parts)

private variable
  j n : Nat

-- One region: shut with these limits, or open with these limits after so many direct solves
data Region : Set where
  shut-with : (low high : Nat) → Region
  open-with : (low high solves : Nat) → Region

region : Part j → Region
region (shut (from-to l h)) = shut-with l h
region (going S)            = open-with (low S) (high S) (D.paid S)

-- The limits, what five were found to share, the pairs, triples and fours that were paid, and the parts of the direct count
record Seen : Set where
  constructor seen
  field
    between           : Limits
    found-share       : Maybe Nat
    threes-paid fours-paid : Nat
    directly          : Maybe (List Region)
open Seen public

module _ (as : Family (Block j) n) where
  open Resolve if-gaining by-frequency as (each tuples as)

  start : Phase j n
  start = begin (fresh (each tuples as)) (from-to 0 (all-singles (each tuples as))) []

  after : List Budget → Phase j n
  after gs = turns gs start

seen-of : Phase j n → Seen
seen-of (adding s)       = seen (limits s) nothing (size (paid s)) (size (answers s)) nothing
seen-of (counting s f c) = seen (whole c) (their f) (size (paid s)) (size (answers s)) (just (all-of (parts c)))
  where
  their : Maybe (Found _) → Maybe Nat
  their nothing  = nothing
  their (just f) = just (shares f)
  all-of : List (Part _) → List Region
  all-of []       = []
  all-of (p ∷ ps) = region p ∷ all-of ps

count : Family (Block j) n → List Budget → Seen
count as gs = seen-of (after as gs)

private
  x y z w : Var 4
  x = inr (inr (inr (inl tt)))
  y = inr (inr (inl tt))
  z = inr (inl tt)
  w = inl tt

  four-bits : Problem 4 → Block 4
  four-bits = block 4 ((((tt , x) , y) , z) , w)

  -- For three budgets in a turn
  _,_,,_ : Nat → Nat → Nat → Budget
  _,_,,_ = budget

------------------------------------------------------------------------
-- 1. The chain of CA37E: x is 0, x = y, y = z, z = w, and w is b. CA36E's verdict names the same five blocks in both, and the sum is 15 in both. If b is 0,
-- all five share 0000 and the union has 16 tuples. If b is 1, they share nothing, and it has 15.

-- No five are found to share something, so all five fours are paid, and then the five are named. Nothing is added to the limit for that.
only-named : (count (chain false) (100 , 100 ,, 0 ∷ []) ≡ seen (from-to 15 24) nothing 20 5 (just (open-with 15 24 0 ∷ [])))
           × (count (chain true) (100 , 100 ,, 0 ∷ []) ≡ seen (from-to 15 24) nothing 20 5 (just (open-with 15 24 0 ∷ [])))
only-named = refl , refl

-- The direct count tells them apart. There are 2^5 - 5 - 1 = 26 choices of two or more blocks, and here each is solved.
told-apart : (count (chain false) (100 , 100 ,, 26 ∷ []) ≡ seen (from-to 16 16) nothing 20 5 (just (open-with 16 16 26 ∷ [])))
           × ((count (chain true) (100 , 100 ,, 26 ∷ []) ≡ seen (from-to 15 15) nothing 20 5 (just (open-with 15 15 26 ∷ [])))
           × ((by-table (chain false) ≡ 16) × (by-table (chain true) ≡ 15)))
told-apart = refl , refl , refl , refl

-- One more tuple for five that are only named would be wrong: the lower limit would be 16, and the union has 15.
not-for-named : at-least-with 1 (each tuples (chain true)) (ledger (from-nothing (chain true) ((100 , 100) ∷ []))) (answers (from-nothing (chain true) ((100 , 100) ∷ []))) ≡ 16
not-for-named = refl

------------------------------------------------------------------------
-- 2. Five that are found

-- One tuple, five times. The ten pairs tell all triples, and the five are found. What the sum takes for the fours is 5, so the lower limit is
-- 5 - 10 + 10 - 5 + 1 = 1. The blocks have one tuple, so the single region can't have more. That is the number, without a four and without a direct solve.
the-same-five : count five-points (100 , 100 ,, 0 ∷ []) ≡ seen (from-to 1 1) (just 1) 10 0 (just (shut-with 1 1 ∷ []))
the-same-five = refl

-- CA36R pays the five fours and ends with a lower limit of 0 and an upper one of 5 here (CA36R.Controls.same-five).

-- x is 0, y is 0, z is 0, x = y, and the last block has x and z 0. With the excess the limit is 8, and that is the number. Eleven direct solves show
-- that there are no more.
found-and-counted : (count two-are-enough (100 , 100 ,, 0 ∷ []) ≡ seen (from-to 8 9) (just 1) 15 0 (just (open-with 8 9 0 ∷ [])))
                  × ((count two-are-enough (100 , 100 ,, 11 ∷ []) ≡ seen (from-to 8 8) (just 1) 15 0 (just (open-with 8 8 11 ∷ [])))
                  × (by-table two-are-enough ≡ 8))
found-and-counted = refl , refl , refl

-- All five share 000, but anchors of two don't see it. The fours are paid, and the direct count comes after them.
not-found : count three-are-needed (100 , 100 ,, 99 ∷ []) ≡ seen (from-to 8 8) nothing 20 5 (just (open-with 8 8 20 ∷ []))
not-found = refl

------------------------------------------------------------------------
-- 3. Each budget for itself

-- With too little for the triples, or for the fours, there is no change to direct counting, however much is there for it.
too-small : (count (chain false) (19 , 99 ,, 99 ∷ []) ≡ seen (from-to 0 40) nothing 19 0 nothing)
          × (count (chain false) (100 , 4 ,, 99 ∷ []) ≡ seen (from-to 14 40) nothing 20 4 nothing)
too-small = refl , refl

-- With one solve too few the limits are safe, and 20 is better than the 24 from before. The next turn needs only the last one, though it may have more, for fours as well.
one-too-few : (count (chain false) (100 , 100 ,, 25 ∷ []) ≡ seen (from-to 15 20) nothing 20 5 (just (open-with 15 20 25 ∷ [])))
            × (count (chain false) (100 , 100 ,, 25 ∷ 100 , 100 ,, 99 ∷ []) ≡ seen (from-to 16 16) nothing 20 5 (just (open-with 16 16 26 ∷ [])))
one-too-few = refl , refl

-- If the sum gives the number, nothing is counted directly. Four blocks in a ring, as in CA36R
the-sum-is-enough : count in-a-ring (100 , 100 ,, 99 ∷ 100 , 100 ,, 99 ∷ []) ≡ seen (from-to 7 7) nothing 10 1 nothing
the-sum-is-enough = refl

------------------------------------------------------------------------
-- 4. Regions. Five blocks with w = b: x is 0, y is 0, z is 0, x = y, and both x and z are 0. They show eight tuples, as in section 2. With the other w
-- there is one block of four tuples, or there are five again.

half : Bool → Family (Block 4) n → Family (Block 4) (suc (suc (suc (suc (suc n)))))
half b as = ((((as , four-bits (w is b ∷ x is false ∷ [])) , four-bits (w is b ∷ y is false ∷ [])) , four-bits (w is b ∷ z is false ∷ [])) , four-bits (w is b ∷ x ≐ y ∷ [])) , four-bits (w is b ∷ x is false ∷ z is false ∷ [])

one-alone : Family (Block 4) 6
one-alone = half false (tt , four-bits (w is true ∷ x is true ∷ []))

both-halves : Family (Block 4) 10
both-halves = half false (half true tt)

-- The single block is a region whose number is known. Its choices with the others aren't looked at: it is eleven solves as without it.
shut-at-once : (count one-alone (200 , 100 ,, 99 ∷ []) ≡ seen (from-to 12 12) (just 1) 20 0 (just (open-with 8 8 11 ∷ shut-with 4 4 ∷ []))) × (by-table one-alone ≡ 12)
shut-at-once = refl , refl

-- With 15 the first region is counted, and four are left for the second. That is enough for a better upper limit of the union. Another turn goes on from there,
-- and pays 22 in all, as one turn does.
one-after-the-other : (count both-halves (200 , 200 ,, 15 ∷ []) ≡ seen (from-to 15 17) (just 1) 55 0 (just (open-with 8 8 11 ∷ open-with 7 9 4 ∷ [])))
                    × ((count both-halves (200 , 200 ,, 15 ∷ 200 , 200 ,, 15 ∷ []) ≡ seen (from-to 16 16) (just 1) 55 0 (just (open-with 8 8 11 ∷ open-with 8 8 11 ∷ [])))
                    × ((count both-halves (200 , 200 ,, 99 ∷ []) ≡ seen (from-to 16 16) (just 1) 55 0 (just (open-with 8 8 11 ∷ open-with 8 8 11 ∷ []))) × (by-table both-halves ≡ 16)))
one-after-the-other = refl , refl , refl , refl
