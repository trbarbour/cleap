{-# OPTIONS --safe --cubical-compatible #-}

-- A fast path between products is accepted by its projections. With two fields of one type a swap has the right type.
-- expect: UnequalTerms
-- because: b != a
module CA9A.SwappedFields where

open import Kics.Base
open import CA9A.Products

accepted : (e : Entry Nat Nat) → reverse e ≡ repair (entries Nat Nat) (reversed Nat Nat) e
accepted = repair-justify (entries Nat Nat) (reversed Nat Nat) reverse
  ((λ { (entry a b) → refl }) , (λ { (entry a b) → refl }))

refused : (e : Entry Nat Nat) → swapped e ≡ repair (entries Nat Nat) (reversed Nat Nat) e
refused = repair-justify (entries Nat Nat) (reversed Nat Nat) swapped
  ((λ { (entry a b) → refl }) , (λ { (entry a b) → refl }))
