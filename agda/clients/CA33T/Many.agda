{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T, the part that runs: many rows, asked for by number, go into one text of CA33I. They are selected
-- chunk after chunk with CA33H's kept levels, where a half that nobody uses gives way. A number without a row leaves
-- no place in the text. So beside the text there is a list that says for each number which place is its own, or
-- that it has none. No proof is here.
module CA33T.Many where

open import Kics.Base
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (Keys ; map)
open import CA22B.Text using (Symbol)
open import CA29G.Route using (solved)
open import CA31H.Chunks using (flat ; one-more-than)
open import CA31I.Place using (Place)
open import CA31T.Index using (Index ; made)
open import CA31T.Readers using (place-at)
open import CA32H.Levels using (root ; no-levels)
open import CA32H.Pages using (All-blocks)
open import CA32I.Saved using (Code ; meaning)
open import CA32T.Reader using (Reply)
open import CA33H.Pages using (replacing-pages)
open import CA33I.Together using (present ; text-of-all)

-- How rows are selected. The result doesn't depend on it.
record Rule : Set where
  constructor rule
  field
    levels  : Nat                    -- with both halves, on each way down
    earlier : Nat                    -- chunks that count besides the present one
    uses    : Nat                    -- numbers that a half needs to stay
    less    : Nat                    -- the size of a chunk less one
open Rule public

-- The places are counted from `n`.
slots : {A : Set} → Nat → List (Maybe A) → List (Maybe Nat)
slots n []             = []
slots n (nothing ∷ xs) = nothing ∷ slots n xs
slots n (just _ ∷ xs)  = just n ∷ slots (suc n) xs

record Written : Set where
  constructor written
  field
    text   : List Symbol
    places : List (Maybe Nat)
open Written public

module _ (c : Code) (f : Nat) (δ : Decisions) (m : Nat) (ws : Keys m) where

  private
    p = meaning c

  selected : Index m ws δ p → All-blocks m ws δ f p → Rule → List Nat → List (Maybe (Reply c f δ m ws))
  selected I R (rule d w u s) ks = flat (replacing-pages m ws δ f p w u I R (no-levels d m zero R) [] (one-more-than s ks))

  -- The same index of splits leads from a row to its place.
  placed-at : Index m ws δ p → Maybe (Reply c f δ m ws) → Maybe (Place f δ p)
  placed-at I = mapMaybe λ (ρ , _) → place-at m ws δ f p I ρ

  as-text : List (Maybe (Place f δ p)) → Written
  as-text xs = written (text-of-all c f δ (present xs)) (slots 0 xs)

  write-rows : Rule → List Nat → Written
  write-rows r ks = from (made m ws δ p) (root m zero (solved m ws δ f p))
    where
    from : Index m ws δ p → All-blocks m ws δ f p → Written
    from I R = as-text (map (placed-at I) (selected I R r ks))
