{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T, the two readers with one index. CA31H's pages keep CA31I's index of splits from chunk to
-- chunk, and still halve the blocks anew for each chunk. A reply can be handed to CA31I's reader, which
-- goes on from there in the order of the search with the same index. No proof is here.
module CA31T.Readers where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA19B.Plan using (Plan)
open import CA23G.Cursor using (ask)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved ; with-end)
open import CA30H.Batch using (listed ; own ; rows-of)
open import CA30I.Reader
open import CA31H.Chunks using (Blocks ; Chunk ; all-of ; flat ; one-more-than)
open import CA31I.Place using (Place ; place ; choices ; standing)
import CA31I.Place as Place
open import CA31T.Index

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  ------------------------------------------------------------------------
  -- 1. Many numbers. Each row follows the index on its own.

  led : {X : Set} → Splits m ws δ δ p → Maybe (Bits m × X) → Maybe (Won m A)
  led d nothing        = nothing
  led d (just (ρ , _)) = with-end m ws δ f p ρ (followed m ws δ d f ρ)

  replies : Splits m ws δ δ p → Blocks m ws δ f p → List Nat → List (Maybe (Won m A))
  replies d bs ks = go (listed ks (rows-of m bs ks))
    where
    go : List _ → List (Maybe (Won m A))
    go rs = listed rs (own (led d) rs)

  -- The index is an argument, so all chunks have the same one.
  indexed-pages : Index m ws δ p → Blocks m ws δ f p → List (Chunk Nat) → List (List (Maybe (Won m A)))
  indexed-pages I bs []       = []
  indexed-pages I bs (c ∷ cs) = replies (Index.shared I) bs (all-of c) ∷ indexed-pages I bs cs

  with-one-index : Nat → List Nat → List (Maybe (Won m A))
  with-one-index s ks = flat (indexed-pages (made m ws δ p) (solved m ws δ f p) (one-more-than s ks))

  ------------------------------------------------------------------------
  -- 2. CA31I's reader with the index

  blocks-with : Index m ws δ p → List (Ready A)
  blocks-with I = walked m ws δ 0 (Index.shared I) []

  back-with : Index m ws δ p → Place f δ p → Maybe (At {A} f)
  back-with I x = standing f (Place.row x) (downwards m ws δ 0 (Index.shared I) (choices x) [])

  ------------------------------------------------------------------------
  -- 3. From a requested row to that reader

  place-at : Index m ws δ p → Bits m → Place f δ p
  place-at I ρ = place (chosen m ws δ (Index.shared I) ρ) (cells-at m ws δ (Index.shared I) ρ)

  -- The row's own result, and the next ones of the search
  on-from : Index m ws δ p → Nat → Bits m → List A
  on-from I k ρ = ask (shown f) (after f) k (back-with I (place-at I ρ))
