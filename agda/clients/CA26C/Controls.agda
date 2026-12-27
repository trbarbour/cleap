{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C, closed cases of the landed clients: a partition with its addresses, and three
-- ways in which the two questions visit less than the ordinary search. The numbers of nodes
-- are Agda's own, recorded here.
module CA26C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Sound using () renaming (nodes to count)
open import CA19F.Package using (route; tree)
open import CA20F.Controls using (four)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Queries using (carried-offer)
open import CA20F.Use using (none; all-draws; the-sum's)
open import CA24M.Settle using (Client; as-19F; as-20F; ask-quick-of; ask-of)
open import CA26C.Lists
open import CA26C.Visits
open import CA26C.Right

-- CA20F's `carried t u b c` draws `x` up to b, `w` up to u and `y` up to c, and pays
-- `x + 2 * y = t`. The answer has `x` and `w`.
Numbers : Set
Numbers = Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)

module _ (m : Nat) (c : Client) (γ : Numbers) where

  private
    r = route carried-offer [] γ
    T = tree carried-offer [] γ

  first-of second-of : List Address
  first-of  = firsts 99 m c r T
  second-of = seconds 99 m c r T

  -- The verdict, the settled status, and the nodes of both questions and of the ordinary search
  seen : (Verdict × Status) × (Nat × Nat × Nat)
  seen = (snd (ask-quick-of 99 m c carried-offer [] γ) , status (ask-of 99 m c carried-offer [] γ))
       , (length first-of , length second-of , count m [] T)

------------------------------------------------------------------------
-- 1. A partition. Two choices for `x`, and only 0 pays 0. Without evidence both skipped
-- subtrees are searched for the settled status.

partitioned : seen 2 (as-20F none) (four 0 0 2 0) ≡ ((unknown no-evidence , exhausted) , (5 , 2 , 7))
partitioned = refl

its-addresses : (first-of 2 (as-20F none) (four 0 0 2 0) ≡ [] ∷ (true ∷ []) ∷ (true ∷ true ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ (true ∷ true ∷ true ∷ true ∷ []) ∷ [])
              × (second-of 2 (as-20F none) (four 0 0 2 0) ≡ (false ∷ []) ∷ (true ∷ false ∷ []) ∷ [])
its-addresses = refl , refl

-- By the theorem, for this query and its verdict
by-theorem : (first-of 2 (as-20F none) (four 0 0 2 0) ++ second-of 2 (as-20F none) (four 0 0 2 0))
           ~ visited 2 [] (tree carried-offer [] (four 0 0 2 0))
by-theorem = splits 99 2 (as-20F none) carried-offer [] (four 0 0 2 0) no-evidence refl refl

------------------------------------------------------------------------
-- 2. Three ways to visit less

-- The evidence decides. The same query and the same report, with the sum's keys as evidence,
-- and with those of all draws, are known without a second search.
decided-by-evidence : (seen 2 (as-20F the-sum's) (four 0 0 2 0) ≡ ((it-is exhausted , exhausted) , (5 , 0 , 7)))
                    × (seen 2 (as-20F all-draws) (four 0 0 2 0) ≡ ((it-is exhausted , exhausted) , (5 , 0 , 7)))
                    × (seen 2 as-19F             (four 0 0 2 0) ≡ ((it-is exhausted , exhausted) , (5 , 0 , 7)))
decided-by-evidence = refl , refl , refl

-- The part that was walked is cut. That is known at once, and a skipped subtree is left.
cut-at-once : (seen 1 (as-20F none) (four 0 0 1 1) ≡ ((it-is cut , cut) , (2 , 0 , 3))) × (seen 1 as-19F (four 0 0 1 1) ≡ ((it-is cut , cut) , (2 , 0 , 3)))
cut-at-once = refl , refl

-- Unknown, and the first skipped subtree is cut. The second one isn't searched any more.
stops-early : (seen 2 (as-20F none) (four 6 0 2 2) ≡ ((unknown no-evidence , cut) , (5 , 1 , 9)))
            × (seen 2 (as-20F the-sum's) (four 6 0 2 2) ≡ ((unknown too-little-fuel , cut) , (5 , 1 , 9)))
            × (seen 2 as-19F (four 6 0 2 2) ≡ ((unknown too-little-fuel , cut) , (5 , 1 , 9)))
stops-early = refl , refl , refl

------------------------------------------------------------------------
-- 3. Neighbours: nothing is skipped, and everything is.

nothing-skipped : seen 0 (as-20F none) (four 0 0 0 0) ≡ ((it-is exhausted , exhausted) , (1 , 0 , 1))
nothing-skipped = refl

all-skipped : (seen 1 (as-20F none) (four 9 0 1 0) ≡ ((unknown no-evidence , exhausted) , (0 , 3 , 3)))
            × (seen 1 (as-20F the-sum's) (four 9 0 1 0) ≡ ((it-is exhausted , exhausted) , (0 , 0 , 3)))
all-skipped = refl , refl

------------------------------------------------------------------------
-- 4. A client that asks the landed functions one after the other makes its report twice. Then
-- it visits twelve nodes here, and the ordinary search seven.

asked-twice : length (asked-anew 99 2 (as-20F none) (route carried-offer [] (four 0 0 2 0)) (tree carried-offer [] (four 0 0 2 0))) ≡ 12
asked-twice = refl
