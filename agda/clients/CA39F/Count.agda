{-# OPTIONS --safe --cubical-compatible #-}

module CA39F.Count where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA36D.Regions using (as-family)
open import CA37G.Capped
open import CA38D.Cap using (below)
open import CA39F.Select using (Sides ; select)

private variable
  j n : Nat

reply : State {j} → List Nat
reply s = low s ∷ high s ∷ paid s ∷ []

direct : Family (Block j) n → Nat → List Nat
direct as credit = reply (turn credit (capped as))

combine : State {j} → State {j} → List Nat
combine {j} a b = low a + low b ∷ below j (high a + high b) ∷ paid a + paid b ∷ []

separate : Nat → Sides j → List Nat
separate credit (l , r) = second (turn credit (capped (as-family l)))
  where
  second : State → List Nat
  second a = combine a (turn (credit - paid a) (capped (as-family r)))

run : Family (Block j) n → Nat → List Nat → List Nat
run as credit fallback with select as
... | nothing = fallback
... | just (_ , sides) = separate credit sides
