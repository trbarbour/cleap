{-# OPTIONS --safe --cubical-compatible #-}

-- Executable support. Check the primitive classification and value on each byte
-- against the model and the actual one-character parser in Agda.
module CA39O.Decimal where

open import Kics.Base
open import Agda.Builtin.Char using (primNatToChar ; primCharToNat)
open import Agda.Builtin.Nat using (_==_)
open import CA21D.Reading using (digit)
open import Asking using (number)
open import CA22M.Program using (only)

same : Maybe Nat → Maybe Nat → Bool
same nothing nothing = true
same (just a) (just b) = a == b
same _ _ = false

through : Nat → Bool
through zero = true
through (suc n) = (primCharToNat c == n) && (same (digit n) (only (number (c ∷ []))) && through n)
  where c = primNatToChar n

bytes : through 256 ≡ true
bytes = refl
