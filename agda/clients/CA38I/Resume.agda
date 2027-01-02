{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38I, to go on after a stop at any line: from the last number on the screen, and from what
-- says the layout of the screen. That is any text of this search, as in CA37T, or the layout itself,
-- if no text is left.
module CA38I.Resume where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA36I.Layouts using (Layout)
open import CA36I.Envelope using (Row-queries; seal)
open import CA37J.Owner using (Held; holding)
open import CA37T.Owner using (restart; place)

data Survivor : Set where
  a-text    : List Symbol → Survivor
  layout-is : Layout → Survivor                       -- no text, but the user knows the layout

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where

  -- The limit is for the text. Any number is accepted.
  resume : (limit : Nat) → Survivor → Nat → Maybe Held
  resume limit (a-text t)    n = restart R q first old limit t n
  resume limit (layout-is l) n = just (holding (seal l (place R q first old n)) n)
