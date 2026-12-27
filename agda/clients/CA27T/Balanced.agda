{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, the part that runs: the place of the k-th answer with as few probes as there can
-- be, when a probe tells only how many answers came. The place is k, k + 1, ... or L, or there
-- is none within L, and that counts as L + 1. So L - k + 2 places are left, and CA26I's
-- `halve` halves them. It never asks for L + 1.
--
-- `absent-first` is for a client that wants to be told after one probe that there is none. It
-- asks for L first, and then L - k + 1 places are left.
--
-- Both are callers of CA26I, so CA26I's `probing` runs them, and counts probes and transitions.
-- No proof is here.
module CA27T.Balanced where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA26I.Probing

private variable
  R S : Set

mapped : (R → S) → Caller R → Caller S
mapped f (done r)   = done (f r)
mapped f (look w c) = look w λ n → mapped f (c n)

-- A place above L means that there is none.
within    : (L : Nat) → Maybe Nat → Maybe Nat
within-if : Nat → Bool → Maybe Nat
within L nothing  = nothing
within L (just e) = within-if e (e ≤ᵇ L)
within-if e true  = just e
within-if e false = nothing

balanced : (k L : Nat) → Caller (Maybe Nat)
balanced zero        L = done (just 0)
balanced k@(suc k-1) L = mapped (within L) (halve (suc L) k k-1 (suc L - k-1))

absent-first : (k L : Nat) → Caller (Maybe Nat)
absent-if    : (k-1 L : Nat) → Bool → Caller (Maybe Nat)
absent-first zero        L = done (just 0)
absent-first k@(suc k-1) L = look L λ n → absent-if k-1 L (k ≤ᵇ n)
absent-if k-1 L true  = halve L (suc k-1) k-1 (L - k-1)
absent-if k-1 L false = done nothing
