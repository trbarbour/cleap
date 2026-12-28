{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, the pages of CA31T with a tree of kept levels. All chunks have the same index of splits
-- and the same list of blocks. The tree is the same for all, or each chunk changes it for the next one.
-- No proof is here.
module CA32H.Pages where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA19B.Plan using (Plan)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved)
open import CA30H.Batch using (listed ; own)
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than)
open import CA31T.Index using (Splits ; Index) renaming (made to made-index)
open import CA31T.Readers using (led)
open import CA32H.Levels

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  All-blocks : Set
  All-blocks = Root {Bits m → A} m zero

  Levels : Nat → Set
  Levels d = Tree {Bits m → A} d m zero

  module _ {d : Nat} (I : Index m ws δ p) (R : All-blocks) where

    replies-from : Levels d → List Nat → List (Maybe (Won m A))
    replies-from t ks = go (listed ks (rows-from d m R t ks))
      where
      go : List _ → List (Maybe (Won m A))
      go rs = listed rs (own (led m ws δ f p (Index.shared I)) rs)

    -- The tree is an argument, so all chunks have the same one.
    steady-pages : Levels d → List (Chunk Nat) → List (List (Maybe (Won m A)))
    steady-pages t []       = []
    steady-pages t (c ∷ cs) = replies-from t (all-of c) ∷ steady-pages t cs

    -- Each chunk is answered with a tree for its numbers and those of the last one, `js`, and the next
    -- one starts from there. So chunks of one number have a tree for two.
    following-pages : Levels d → List Nat → List (Chunk Nat) → List (List (Maybe (Won m A)))
    following-pages t js []       = []
    following-pages t js (c ∷ cs) = with-tree (next-tree d m zero R t (js ++ all-of c))
      where
      with-tree : Levels d → List (List (Maybe (Won m A)))
      with-tree t = replies-from t (all-of c) ∷ following-pages t (all-of c) cs

  private
    blocks-of-all : All-blocks
    blocks-of-all = root m zero (solved m ws δ f p)

  -- Chunks of one more than `s`. The first `d` levels are kept.
  with-top-levels : (d s : Nat) → List Nat → List (Maybe (Won m A))
  with-top-levels d s ks = from blocks-of-all
    where
    from : All-blocks → List (Maybe (Won m A))
    from R = flat (steady-pages (made-index m ws δ p) R (top-levels d m zero R) (one-more-than s ks))

  -- At most `d` levels on each way down are kept with both halves, where the numbers part.
  with-following-levels : (d s : Nat) → List Nat → List (Maybe (Won m A))
  with-following-levels d s ks = from blocks-of-all
    where
    from : All-blocks → List (Maybe (Won m A))
    from R = flat (following-pages (made-index m ws δ p) R (no-levels d m zero R) [] (one-more-than s ks))
