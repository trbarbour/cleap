{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, what settling from the report saves. The nodes that the first search visits
-- and those of the subtrees that it skipped are together exactly the nodes that the ordinary
-- search visits (CA15E). So settling visits no node again. To search again visits all of
-- them, those of the first search for the second time. This counts calls of the model's
-- functions. What the compiled program does is counted by ca31b/run.py.
module CA31B.Visits where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA15E.Prune
open import CA15E.Sound using (nodes; reference; spared; begin-same; Same)
open import CA18B.Hints using (size; key; hinted)
open import CA18B.Justified using (erased; justified)
open import CA19F.Program using (Point)
open import CA20F.Support using (support)
open import CA20F.Use using (report-on)
open import CA27B.Right using (guard-at)

private variable
  A : Set

------------------------------------------------------------------------
-- The second search stops at the first subtree that is cut.

settling : {n : Nat} → List (Skip n A) → Nat
settling-if : {n : Nat} → Status → List (Skip n A) → Nat
settling []       = 0
settling (u ∷ us) = nodes (fuel u) (decisions u) (erase (subtree u)) + settling-if (status (reference u)) us
settling-if cut       us = 0
settling-if exhausted us = settling us

private
  ≤-both : (a : Nat) {b c : Nat} → b ≤ c → a + b ≤ a + c
  ≤-both zero    h = h
  ≤-both (suc a) h = ≤-both a h

settling-less : {n : Nat} (us : List (Skip n A)) → settling us ≤ spared us
settling-less []       = tt
settling-less (u ∷ us) = ≤-both (nodes (fuel u) (decisions u) (erase (subtree u))) (by (status (reference u)))
  where
  by : (s : Status) → settling-if s us ≤ spared us
  by cut       = tt
  by exhausted = settling-less us

module _ (k m t : Nat) (P : Point) where

  private
    ks = support P
    R = report-on k m t P

  -- What the ordinary search visits for this query
  all-nodes : Nat
  all-nodes = nodes m [] (guard-at t P)

  visited-once : visits R + spared (skipped R) ≡ all-nodes
  visited-once = trans (Same.work-same (begin-same (size ks) (key ks) k m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks) (justified (Point.sum P) t (Point.numbers P) (Point.after P) ks)))
    (cong (nodes m []) (erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) ks))

  -- Both searches of the client together visit at most what the ordinary search does alone.
  -- Searching again visits `visits R` nodes more than that search.
  never-more : visits R + settling (skipped R) ≤ all-nodes
  never-more = subst (visits R + settling (skipped R) ≤_) visited-once (≤-both (visits R) (settling-less (skipped R)))
