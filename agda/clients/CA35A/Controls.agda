{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35A, closed cases, each computed by Agda. x is at most 2. A row (x + y , z) pays the
-- target x + 2y + 1 + 3z. The rows are worked out by hand in the comments.
module CA35A.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune using (visits; skipped)
open import CA15E.Sound using (spared)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Use using (report-on)
open import CA28O.Preset using (resolve; resolve-point)
open import CA28O.Way using (all-on)
open import CA31A.Stock using (yes; no)
open import CA31B.Settle using (settle-tried)
open import CA31B.Visits using (settling)
open import CA19F.Queries using (bundle-offer)
open import Search.Programs using (numᴸ)
open import CA34A.Asked using (x-is; y-below-x; z-is; expected) renaming (Said to Answers)
open import CA34Q.Mapped using (numbers; derived-names)
open import CA35A.Settling

-- "y isn't x", in every branch with x above 0
not-equal : Answers
not-equal = (y-below-x 0 , no) ∷ []

module _ (l : Answers) (t c fuel : Nat) where

  -- What the client says at first, and at last
  first : List (Nat × Nat) × Verdict
  first = quick 2 t c fuel [] 9 all-on l

  last : Outcome (Nat × Nat)
  last = settled 2 t c fuel [] 9 all-on l

  -- The nodes of the first search, those of the settling, and all that was skipped
  work : Nat × Nat × Nat
  work = visits R , settling (skipped R) , spared (skipped R)
    where R = report-on 9 fuel t (resolve-point (derived-names [] 2 t c l) (the-test [] 2 t c))

------------------------------------------------------------------------
-- 1. Depth zero at x = 1 and x = 2, with z = 0. Target 4 is paid by x = y = 1 only, and target 7 by
-- x = y = 2 only. The one answer takes both. Whoever means "y isn't 1" loses target 7 as well.

before : (last [] 4 0 9 ≡ outcome ((2 , 0) ∷ []) exhausted) × (last [] 7 0 9 ≡ outcome ((4 , 0) ∷ []) exhausted)
before = refl , refl

both-gone : (last not-equal 4 0 9 ≡ outcome [] exhausted) × (last not-equal 7 0 9 ≡ outcome [] exhausted)
both-gone = refl , refl

-- Target 5 needs x = 2 and y = 1, and stays. Depth one takes it, and leaves 4 and 7.
neighbour : (last not-equal 5 0 9 ≡ outcome ((3 , 0) ∷ []) exhausted) × (last ((y-below-x 1 , no) ∷ []) 5 0 9 ≡ outcome [] exhausted)
          × (last ((y-below-x 1 , no) ∷ []) 4 0 9 ≡ outcome ((2 , 0) ∷ []) exhausted) × (last ((y-below-x 1 , no) ∷ []) 7 0 9 ≡ outcome ((4 , 0) ∷ []) exhausted)
neighbour = refl , refl , refl , refl

-- Two rows, in the search's order: 7 = 2 + 4 + 1 = 1 + 2 + 1 + 3
in-order : last [] 7 1 9 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted
in-order = refl

------------------------------------------------------------------------
-- 2. Unknown, cut and ended. After "y isn't x" the longest branch asks two questions, if z is 0.

-- An open verdict where the search ended, with a row and without
unknown-ended : (first not-equal 5 0 2 ≡ (((3 , 0) ∷ []) , unknown too-little-fuel)) × (last not-equal 5 0 2 ≡ outcome ((3 , 0) ∷ []) exhausted)
              × (first not-equal 9 0 2 ≡ ([] , unknown too-little-fuel)) × (last not-equal 9 0 2 ≡ outcome [] exhausted)
unknown-ended = refl , refl , refl , refl

-- The same verdict where it was cut
unknown-cut : (first not-equal 9 0 1 ≡ ([] , unknown too-little-fuel)) × (last not-equal 9 0 1 ≡ outcome [] cut)
unknown-cut = refl , refl

-- Told at once. The first search came to the end of its fuel, or all questions were paid for.
told-cut : (first not-equal 5 0 1 ≡ ([] , it-is cut)) × (last not-equal 5 0 1 ≡ outcome [] cut)
told-cut = refl , refl

told-ended : (first not-equal 5 0 9 ≡ (((3 , 0) ∷ []) , it-is exhausted)) × (last not-equal 5 0 9 ≡ outcome ((3 , 0) ∷ []) exhausted)
told-ended = refl , refl

-- With x known only a chain is left. Then the path that always goes on proves the cut.
told-by-path : (first ((x-is 2 , yes) ∷ not-equal) 9 0 0 ≡ ([] , it-is cut)) × (last ((x-is 2 , yes) ∷ not-equal) 9 0 0 ≡ outcome [] cut)
told-by-path = refl , refl

------------------------------------------------------------------------
-- 3. The settling visits subtrees that the first search skipped.

-- Target 9 can't be paid with z = 0, and the solver sees it before the first question. So everything
-- is skipped, and the status comes from the skipped tree alone.
all-skipped : work not-equal 9 0 2 ≡ (0 , 20 , 20)
all-skipped = refl

-- 9 = 2 + 0 + 1 + 6 has a row. The settling stops at the first subtree that is cut: 7 nodes of 26.
some-skipped : (last not-equal 9 2 3 ≡ outcome ((2 , 2) ∷ []) cut) × (work not-equal 9 2 3 ≡ (14 , 7 , 26))
some-skipped = refl , refl

------------------------------------------------------------------------
-- 4. The answers are in the numbers that the solver gets. With x known to be 2 and y not equal to it
-- the draw of x is a numeral, and y's first question is gone.

taken : (resolve (derived-names [] 2 5 0 ((x-is 2 , yes) ∷ not-equal)) (X [] 2 5 0) ≡ numᴸ 2)
      × (resolve (derived-names [] 2 5 0 ((x-is 2 , yes) ∷ (y-below-x 0 , yes) ∷ [])) (Y [] 2 5 0) ≡ numᴸ 2)
      × (resolve (derived-names [] 2 5 0 ((x-is 2 , yes) ∷ (y-below-x 0 , no) ∷ (y-below-x 1 , no) ∷ [])) (Y [] 2 5 0) ≡ numᴸ 0)
taken = refl , refl , refl

------------------------------------------------------------------------
-- 5. The names belong to a supply. At `right []` those of [] speak about x (CA34A), and the client
-- does what the names say.

given : (names-from tree-from : Supply) → Outcome (Nat × Nat)
given s s′ = settle-tried 9 9 bundle-offer s′ (numbers 2 7 1) (derived-names s 2 7 1 not-equal) all-on

supplies : (given [] [] ≡ outcome [] exhausted) × (given (right []) (right []) ≡ outcome [] exhausted)
         × (given [] (right []) ≡ outcome ((2 , 1) ∷ []) exhausted)
supplies = refl , refl , refl
