{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P, what computes: CA27L's `recognise`, with the comparison of two numbers left
-- open. CA27L's own `_is_` counts both numbers down to 0. The builtin `_==_` is one operation
-- on machine numbers when it is compiled.
module CA29P.Recognise where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA24H.Even using (Paid; none; ends; whole; pairs; zeros)
open import Agda.Builtin.Nat public using (_==_)

module With (same? : Nat → Nat → Bool) where

  rows? : List (Nat × Nat) → List (Nat × Nat) → Bool
  rows? []             []             = true
  rows? []             (_ ∷ _)        = false
  rows? (_ ∷ _)        []             = false
  rows? ((x , y) ∷ vs) ((u , v) ∷ ws) = choose (same? x u) (choose (same? y v) (rows? vs ws) false) false

  if-ends : (t b c : Nat) → List (Nat × Nat) → Maybe Paid
  if-ends zero    b c vs = nothing
  if-ends (suc r) b c vs = choose (rows? vs (zeros (suc r) b c)) (just ends) nothing

  -- Which slice of x + y = t are these rows, if any?
  which : (t b c : Nat) → List (Nat × Nat) → Maybe Paid
  which t b c vs = choose (rows? vs []) (just none) (choose (rows? vs (pairs t b c)) (just whole) (if-ends t b c vs))

open With _==_ public
