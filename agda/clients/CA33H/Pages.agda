{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H, CA32H's pages with the rule for what gives way. No proof is here.
module CA33H.Pages where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys)
open import CA19B.Plan using (Plan)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved)
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than)
open import CA31T.Index using (Index) renaming (made to made-index)
open import CA32H.Levels
open import CA32H.Pages using (All-blocks ; Levels ; replies-from)
open import CA33H.Policy

-- The first `w` of them
newest : {A : Set} → Nat → List A → List A
newest zero    _        = []
newest (suc w) []       = []
newest (suc w) (x ∷ xs) = x ∷ newest w xs

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- `w` earlier chunks count, and a half needs `u` of the numbers.
  module _ {d : Nat} (w u : Nat) (I : Index m ws δ p) (R : All-blocks m ws δ f p) where

    -- `old` are the numbers of the last chunks, the newest first. At most `w` of them are carried on.
    replacing-pages : Levels m ws δ f p d → List (List Nat) → List (Chunk Nat) → List (List (Maybe (Won m A)))
    replacing-pages t old []       = []
    replacing-pages t old (c ∷ cs) = with-tree (renewed-tree u d m zero R t (flat (all-of c ∷ old)))
      where
      with-tree : Levels m ws δ f p d → List (List (Maybe (Won m A)))
      with-tree t = replies-from m ws δ f p I R t (all-of c) ∷ replacing-pages t (newest w (all-of c ∷ old)) cs

  -- Chunks of one more than `s`, and at most `d` levels with both halves on each way down
  with-replacement : (d w u s : Nat) → List Nat → List (Maybe (Won m A))
  with-replacement d w u s ks = from (root m zero (solved m ws δ f p))
    where
    from : All-blocks m ws δ f p → List (Maybe (Won m A))
    from R = flat (replacing-pages w u (made-index m ws δ p) R (no-levels d m zero R) [] (one-more-than s ks))
