{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H: a `force` that gives the consumer something else than the value has no law, and the theorems aren't for it.
-- expect: UnequalTerms
-- because: !=
module CA37H.DropsWork where

open import Kics.Base
open import CA37H.Right using (Lawful)

accepted : Lawful (λ x f → f x)
accepted x f = refl

refused : (n : Nat) → (λ (x : Nat) (f : Nat → Nat) → f 0) n suc ≡ suc n
refused n = refl
