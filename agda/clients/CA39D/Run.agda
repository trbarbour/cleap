{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Run where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (from-to)
open import CA31P.Hints using (Hints)
open import CA32D.Many using (if-gaining)
open import CA38R.First using (Cap ; cut-limits)
open import CA39D.Store
open import CA39D.Ordinary using (module Client)
open import CA39D.Regions using (module Regional)

module _ {j n : Nat} (xs : Family (Block j) n) (ns : Family Nat n)
         (zs : Hints n) (period : Maybe Nat) where
  open For xs
  open Client xs ns period

  answer : Policy → Cap → Nat → List Nat
  answer p c g = after (run p g zs)
    where
    after : C.State × Cache → List Nat
    after (s , t) = present out
      where
      open Regional xs (kept t)
      used = size (C.paid s)
      out = direct (g - used) (begun if-gaining ns (C.its-ledger s) (cut-limits c j (C.limits s)))
      -- Consume the count once. Separate projections can repeat the walk.
      present : Count → List Nat
      present (count (from-to l h) ps) = l ∷ h ∷ used ∷ paid-in-all ps ∷ made t ∷ evicted t ∷ []
