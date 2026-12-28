{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T, the part that runs: a row that was asked for by its number gets a text, and another process
-- makes a reader from that text. Both sides have the plan as CA32I's code, so the plan's meaning is the
-- common ground of CA32H's numbers and CA31I's places. Only the place goes into the text. The index of
-- splits, the solved blocks and the kept levels are made again from the request. The other process may
-- request other keys, or the same ones in another order. No proof is here.
module CA32T.Reader where

open import Kics.Base
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA22B.Text using (Symbol)
open import CA23G.Cursor using (ask)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved)
open import CA30I.Reader using (shown ; after)
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than)
open import CA31I.Place using (Place ; written-out)
open import CA31T.Index using (Index ; made)
open import CA31T.Readers using (place-at)
open import CA32H.Levels using (root ; no-levels ; next-tree)
open import CA32H.Pages using (All-blocks ; Levels ; replies-from)
open import CA32I.Saved

module _ (c : Code) (f : Nat) (δ : Decisions) (m : Nat) (ws : Keys m) where

  private
    p = meaning c

  -- A reply: the row, its route and its result
  Reply : Set
  Reply = Won m (List Bool)

  ------------------------------------------------------------------------
  -- 1. The text of a requested row: the choices and the bits that the row has on its way down the plan

  text-of : Place f δ p → List Symbol
  text-of x = encode (saved this-version c (written-out f δ x))

  text-at : Index m ws δ p → Bits m → List Symbol
  text-at I ρ = text-of (place-at m ws δ f p I ρ)

  Told : Set
  Told = Reply × List Symbol

  with-text : Index m ws δ p → Maybe Reply → Maybe Told
  with-text I = mapMaybe λ w → w , text-at I (fst w)

  ------------------------------------------------------------------------
  -- 2. What a process makes for itself and never writes. `d` levels at most stay between chunks. `last` has the
  -- numbers of the chunk before.

  record Caches (d : Nat) : Set where
    constructor caches
    field
      splits-of  : Index m ws δ p
      all-blocks : All-blocks m ws δ f p
      levels     : Levels m ws δ f p d
      last       : List Nat

  fresh : (d : Nat) → Caches d
  fresh d = with-blocks (root m zero (solved m ws δ f p))
    where
    with-blocks : All-blocks m ws δ f p → Caches d
    with-blocks R = caches (made m ws δ p) R (no-levels d m zero R) []

  select : {d : Nat} → Caches d → List Nat → List (Maybe Told) × Caches d
  select {d} (caches I R t js) ks = with-tree (next-tree d m zero R t (js ++ ks))
    where
    with-tree : Levels m ws δ f p d → List (Maybe Told) × Caches d
    with-tree t = map (with-text I) (replies-from m ws δ f p I R t ks) , caches I R t ks

  -- Chunk after chunk, as they are read
  pages : {d : Nat} → Caches d → List (Chunk Nat) → List (List (Maybe Told))
  pages {d} C []       = []
  pages {d} C (c ∷ cs) = by (select C (all-of c))
    where
    by : List (Maybe Told) × Caches d → List (List (Maybe Told))
    by (rs , C) = rs ∷ pages C cs

  -- THE REPLIES TO A LONG LIST, each with its text: chunks of one more than `s`, and `d` levels between them
  numbered : {d : Nat} → Caches d → Nat → List Nat → List (Maybe Told)
  numbered C s ks = flat (pages C (one-more-than s ks))

  ------------------------------------------------------------------------
  -- 3. A reader: a state from which it goes on in the order of the search, and caches for rows by number

  record Reader (d : Nat) : Set where
    constructor reader
    field
      state : Here c f δ
      kept  : Caches d
  open Reader public

  with-caches : (d : Nat) → Refusal ⊎ Here c f δ → Refusal ⊎ Reader d
  with-caches d (inl r) = inl r
  with-caches d (inr s) = inr (reader s (fresh d))

  restored : (d : Nat) → List Symbol → Refusal ⊎ Reader d
  restored d text = with-caches d (restore c f δ text)

  -- The row's own result and the next ones of the search
  read-on : {d : Nat} → Nat → Reader d → List (List Bool)
  read-on k r = ask (shown f) (after f) k (just (state r))

  selected : {d : Nat} → Reader d → List Nat → List (Maybe Told) × Reader d
  selected (reader s C) ks = by (select C ks)
    where
    by : List (Maybe Told) × Caches _ → List (Maybe Told) × Reader _
    by (rs , C) = rs , reader s C
