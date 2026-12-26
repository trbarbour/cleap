{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K, the client that is compiled. It makes the requests of CA18F's client of any
-- service, and keeps a summary of each reply: how many answers, their sum, and the phase.
-- Whoever reads a summary has read every answer of the reply. `twice` is a control that
-- asks twice for one reply. No proof is here.
module CA19K.Client where

open import Kics.Base
open import CA11F.Machine using (onto)
open import CA17B.Machine using (Phase)
open import CA18F.Replies

record Summary : Set where
  constructor summary
  field
    count total : Nat
    stage       : Phase

counted : List Nat → Phase → Nat → Nat → Summary
counted []       p n s = summary n s p
counted (v ∷ vs) p n s = counted vs p (suc n) (v + s)

summarise : Reply Nat → Summary
summarise (reply vs p) = counted vs p 0 0

module Summed {A B : Set} (see : Reply A → B) (M : Service A) where
  open Service M

  -- `answered` gets the state after the request, so nothing is searched twice.
  once     : List (Nat × Nat) → S → List B
  answered : List (Nat × Nat) → S → List B
  once []             s = []
  once ((k , q) ∷ qs) s = answered qs (asked k q s)
  answered qs s = see (reply (onto (held s) []) (seen s)) ∷ once qs (taken s)

  twice : List (Nat × Nat) → S → List B
  twice []             s = []
  twice ((k , q) ∷ qs) s = see (reply (onto (held (asked k q s)) []) (seen (asked k q s))) ∷ twice qs (taken (asked k q s))
