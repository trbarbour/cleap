{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S, the part that runs. Which tuples can a selection show at all? That depends on
-- the selected names and on the caller's conditions, and not on the search. The same readout as
-- for the search, CA21J's `tuples`, is asked about ONE free alternative over all bits, under
-- the caller's conditions. So repeated coordinates, equalities and preset bits are all taken
-- into account by the solver that is there already. There is no proof here.
module CA23S.Universe where

open import Kics.Base
open import CA13H.Language using (Val ; Problem)
open import CA15B.Program using (none)
open import CA15D.Rows using (map)
open import CA18C.Regions using (on-top)
open import CA19D.Spec using (branch)
open import CA20E.Count using (Found)
open import CA21J.Tuples using (Selection ; tuples)

-- Nothing read, nothing shown apart, no condition
free : (w : Nat) → Found w 0
free w = none w , (tt , branch 0 [])

-- The caller's conditions, said of all k + n bits
of-all : (n k : Nat) → Problem k → Problem (k + n)
of-all n k = map (on-top n k)

universe : (n k j : Nat) → Selection (k + n) j → Problem k → List (Val j)
universe n k j s cs = tuples (k + n) 0 j s [] (of-all n k cs) (free (k + n) ∷ [])
