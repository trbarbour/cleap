{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O, the cost: how many rows `verdict` checks. Each of these checks takes at most 22
-- operations (CA28K.Work.check-cost).
module CA29O.Work where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose)
open import CA28K.Check using (check)
open import CA29O.Page

module _ (p t b c fuel : Nat) where

  -- `checks` stops at the first row that fails.
  looked-at : Nat → List (Nat × Nat) → Nat
  looked-at i []       = 0
  looked-at i (v ∷ vs) = suc (choose (check p t b c fuel i v) (looked-at (suc i) vs) 0)

  -- None for a page that is too long. Else its rows, and the one that would be next.
  row-checks : (start most : Nat) → List (Nat × Nat) → Nat
  row-checks start most rows = choose (fits most rows) (suc (looked-at start rows)) 0

  private
    at-most : (i n : Nat) (vs : List (Nat × Nat)) → fits n vs ≡ true → looked-at i vs ≤ n
    at-most i n       []       h = tt
    at-most i zero    (_ ∷ _)  ()
    at-most i (suc n) (v ∷ vs) h = by (check p t b c fuel i v)
      where
      by : (d : Bool) → choose d (looked-at (suc i) vs) 0 ≤ n
      by true  = at-most (suc i) n vs h
      by false = tt

  -- Whatever was sent, one check more than the rows that were asked for
  checks-most : (start most : Nat) (rows : List (Nat × Nat)) → row-checks start most rows ≤ suc most
  checks-most start most rows = by (fits most rows) refl
    where
    by : (d : Bool) → fits most rows ≡ d → choose d (suc (looked-at start rows)) 0 ≤ suc most
    by true  h = at-most start most rows h
    by false h = tt
