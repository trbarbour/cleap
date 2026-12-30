{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34G, closed cases with limits written by hand: two terms that want different edges, terms that overlap, and a term that is 0.
module CA34G.Controls where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block)
open import CA29D.Controls using (x-true ; h-true)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (union-of)
open import CA30D.Controls using (four)
open import CA30E.Plan using (Plan ; forest-of ; in-order)
open import CA33G.Controls using (first ; second ; one-or-other ; by-first)
open import CA33G.Sum using (Terms ; weighs ; only ; ones ; upper-limit)
open import CA34G.Exact using (shared-best)
open import CA34G.Forests hiding (first)

private variable
  j n : Nat

-- Lower and upper limit of the shared forest, of the separate ones, of the better ones, and the mass of the union
seen : Terms j → Family (Block j) n → List Nat
seen Ps as = lowest (l shared) ∷ highest (l shared) ∷ lowest (l separate) ∷ highest (l separate) ∷ lowest (l both) ∷ highest (l both) ∷ total (weighs _ Ps) (fst (union-of as)) ∷ []
  where
  l : Way → Limits
  l way = limits-by way Ps as

------------------------------------------------------------------------
-- 1. DIFFERENT EDGES. The blocks show 00 01, then 00 10, then 01 10, so each two of them share one tuple. Where the first bit is 0, both edges lead to the
-- first block. Where it is 1, the edge is between the other two. One forest has two of the three edges, and all three are needed.
triangle : Family (Block 2) 3
triangle = ((tt , two-of (x is false ∷ [])) , two-of (h is false ∷ [])) , two-of (x ≢ h ∷ [])

different-edges : seen by-first triangle ≡ 3 ∷ 4 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []
different-edges = refl

-- No single forest for both terms has less than 4, in any order of the blocks.
no-single-forest : (Q : Plan 0 3) → 4 ≤ upper-limit by-first (forest-of Q) (in-order Q triangle)
no-single-forest = shared-best triangle by-first refl

-- Each term alone is exact, with its own forest.
each-alone : (seen (only first true (ones 2) ∷ []) triangle ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) × (seen (only first false (ones 2) ∷ []) triangle ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ [])
each-alone = refl , refl

------------------------------------------------------------------------
-- 2. OVERLAPPING TERMS, `the first bit is 1` and `the second bit is 1`, for four blocks that take turns. The union has 01, 10 and 11, and 11 weighs 2.
overlapping : seen one-or-other (four x-true h-true x-true h-true) ≡ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ []
overlapping = refl

-- With the same terms and other blocks the separate forests also have the higher lower limit, since they ask for other triples: 3 to 5 becomes 4 to 4.
both-ends : seen one-or-other (four (two-of (h is false ∷ [])) (two-of (x ≢ h ∷ [])) x-true h-true) ≡ 3 ∷ 5 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ []
both-ends = refl

-- It can also be the other way round. The heaviest forest for a term isn't always the one with the best triples, so the better limit is taken.
lower-is-worse : seen (only first false (ones 2) ∷ ((tt , (1 , 1)) , (1 , 3)) ∷ [])
                      ((four x-true (two-of (x ≐ h ∷ h is false ∷ [])) (two-of (x ≐ h ∷ x ≢ h ∷ [])) (two-of (x ≐ h ∷ [])) , two-of (h is false ∷ [])) , two-of (x ≢ h ∷ []))
                 ≡ 10 ∷ 11 ∷ 9 ∷ 11 ∷ 10 ∷ 11 ∷ 10 ∷ []
lower-is-worse = refl

------------------------------------------------------------------------
-- 3. A TERM THAT IS 0 adds nothing to any limit, wherever it stands. No terms: all is 0.
nought-term : Terms 2
nought-term = ((tt , (0 , 0)) , (0 , 0)) ∷ []

with-nought : (seen (nought-term ++ by-first) triangle ≡ seen by-first triangle) × ((seen (by-first ++ nought-term) triangle ≡ seen by-first triangle)
            × ((seen nought-term triangle ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) × (seen [] triangle ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])))
with-nought = refl , (refl , (refl , refl))
