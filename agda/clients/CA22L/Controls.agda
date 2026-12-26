{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L, closed cases, with the answers written by hand, and two rules that are wrong.
module CA22L.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune hiding (finish)
open import CA18B.Hints using (size; items)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Support
open import CA20F.Judge
open import CA20F.Use
open import CA20F.Queries using (carried-offer)
open import CA20F.Controls using (four; two; wider-at; carried-at; weighed-at)
open import CA22L.Cost
open import CA22L.Judge
open import CA22L.Use

------------------------------------------------------------------------
-- 1. Each reason. `wider t u b c` draws `w`, which nothing uses. The sum has six keys, and
-- all draws together have nine.

asked : Evidence → (m : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat) → List (Nat × Nat) × Verdict
asked v m γ = ask-quick-once 99 m v wider-offer [] γ

wider-says : (asked none      6 (four 4 3 4 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown no-evidence))
           × (asked all-draws 6 (four 4 3 4 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown too-little-fuel))
           × (asked the-sum's 6 (four 4 3 4 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
           × (asked all-draws 9 (four 4 3 4 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
wider-says = refl , refl , refl , refl

-- Refuted at the root, with fuel for all six keys and for five of them
refuted-at-once : (asked the-sum's 6 (four 9 0 4 2) ≡ ([] , it-is exhausted)) × (asked the-sum's 5 (four 9 0 4 2) ≡ ([] , unknown too-little-fuel))
                × (ask-once 99 5 the-sum's wider-offer [] (four 9 0 4 2) ≡ outcome [] cut)
refuted-at-once = refl , refl , refl

-- Too little fuel for the keys, and nothing was skipped: the walk itself knows the status.
nothing-skipped : asked the-sum's 1 (four 0 0 0 2) ≡ ([] , it-is cut)
nothing-skipped = refl

-- A key that is met twenty-eight times is counted once.
weighed-says : ask-quick-once 99 4 the-sum's weighed-offer [] (two 4 11) ≡ ((2 , 9) ∷ [] , it-is exhausted)
weighed-says = refl

-- No package, no keys
ordinary-says : (route area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ plain)
              × (ask-quick-once 99 5 the-sum's area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ ((2 , 2) ∷ [] , it-is exhausted))
ordinary-says = refl , refl

-- With fuel for all draws the verdict doesn't look at the report.
early-says : (r : Route) (P : Point) (t : Nat) (w : Verdict) → r ≡ hints-for t P → at-most (size (keys-of P)) 9 ≡ true → early 99 9 all-draws r w ≡ it-is exhausted
early-says r P t w refl e = by _ e
  where
  by : (b : Bool) → b ≡ true → if-covered 99 9 b w ≡ it-is exhausted
  by true _ = refl

------------------------------------------------------------------------
-- 2. What a decision does. The first key of the sum is decided, then one that isn't in it.

along : List Nat
along = carried-price (support P) [] ∷ carried-price (support P) (first (support P)) ∷ carried-price (support P) ((outside , true) ∷ first (support P)) ∷ []
  where
  P = wider-at 4 3 4 2
  outside : ID
  outside = true ∷ true ∷ true ∷ []
  first : List ID → Decisions
  first []      = []
  first (i ∷ _) = (i , true) ∷ []

along-is : along ≡ 6 ∷ 5 ∷ 5 ∷ []
along-is = refl

------------------------------------------------------------------------
-- 3. The sum alone. "The fuel covers the sum's keys, so the status is `exhausted`." This
-- forgets the part that was walked. Behind the guard `carried` opens `w`, and is cut there.

sum-alone : Nat → Point → Verdict
sum-alone m P = if-covered 99 m (at-most (size (support P)) m) (unknown too-little-fuel)

sum-alone-wrong : (sum-alone 3 (carried-at 2 3 2 1) ≡ it-is exhausted)
                × (ask-quick-once 99 3 the-sum's carried-offer [] (four 2 3 2 1) ≡ ((2 , 3) ∷ [] , it-is cut))
                × (search 3 [] (tree carried-offer [] (four 2 3 2 1)) ≡ outcome ((2 , 3) ∷ []) cut)
sum-alone-wrong = refl , refl , refl

------------------------------------------------------------------------
-- 4. A list with repeated keys. Deciding a key takes off every place where it is listed,
-- and costs one unit of fuel. So the test does change on the way. Here one key is met four
-- times. Before the first choice four are more than the fuel, and at each skipped subtree
-- nothing is open any more.

each-place : List ID
each-place = read (Point.numbers (weighed-at 1 4)) (items (Point.sum (weighed-at 1 4)))

test-changes : (size each-place ≡ 4) × (has-fuel (just each-place) 1 ≡ false) × (all-end (just each-place) (skipped (report-on 99 1 4 (weighed-at 1 4))) ≡ true)
test-changes = refl , refl , refl

-- So one test isn't CA20F's for such a list.
repeated-differs : (judge (just each-place) (report-on 99 1 4 (weighed-at 1 4)) ≡ it-is exhausted)
                 × (judge-once (just each-place) 1 (report-on 99 1 4 (weighed-at 1 4)) ≡ unknown too-little-fuel)
repeated-differs = refl , refl
