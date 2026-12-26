{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21E, the part that runs: how many assignments succeed, fail and are halted at a
-- given fuel. Each end of the search is weighted by the requested keys that its route and
-- the decisions before it left open. No assignment is made. No proof is here.
module CA21E.Fates where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (Tree ; Decisions)
open import CA14C.Program using (Keys)
open import CA18D.Word using (need)
open import CA19B.Table using (follow)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; End ; ends)

-- One multiplication for each open key
two^ : Nat → Nat
two^ zero    = 1
two^ (suc k) = two^ k * 2

record Fates : Set where
  constructor fates
  field
    winning losing halting : Nat
open Fates public

none : Fates
none = fates 0 0 0

add : {A : Set} → Kind A → Nat → Fates → Fates
add (won _) w (fates a b c) = fates (w + a) b c
add lost    w (fates a b c) = fates a (w + b) c
add halted  w (fates a b c) = fates a b (w + c)

weight : {A : Set} (m : Nat) → Keys m → Decisions → End A → Nat
weight m ws δ (r , _) = two^ (need m (follow δ r) ws)

-- One pass over the ends
tally : {A : Set} (m : Nat) → Keys m → Decisions → List (End A) → Fates
tally m ws δ []       = none
tally m ws δ (e ∷ es) = add (snd e) (weight m ws δ e) (tally m ws δ es)

count : {A : Set} (m : Nat) → Keys m → Nat → Decisions → Tree A → Fates
count m ws f δ t = tally m ws δ (ends f δ t)
