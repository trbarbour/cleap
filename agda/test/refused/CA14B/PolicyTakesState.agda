{-# OPTIONS --safe --cubical-compatible #-}

-- A policy is given a phase in the place where this one wants the machine's state.
-- expect: UnequalTerms
-- because: Phase !=< (State Nat)
module CA14B.PolicyTakesState where

open import Kics.Base
open import CA11F.Machine using (State; pending; phase)
open import CA14B.Client

accepted : Policy Nat Phase
accepted = policy paused λ _ _ now → now , more 0

refused : Policy Nat Phase
refused = policy paused λ _ _ now → phase {Nat} now , more 0
