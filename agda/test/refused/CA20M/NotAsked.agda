{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M: the theorem isn't given for a guard that asks for one of the draws only.
-- expect: UnequalTerms
-- because: false != true
module CA20M.NotAsked where

open import Kics.Base
open import Kics.Runtime using (status)
open import CA18B.Fee using (fee)
open import CA18B.Syntax using (Guard)
open import CA19H.Rule using (rule)
open import CA20M.Outside using (partial-guard)
open import CA20M.Right using (reference; status-right)

accepted : (t b c m : Nat) → status (reference (Guard.sum fee) t b c m) ≡ rule b c m
accepted = status-right (Guard.sum fee) refl

wrong : (t b c m : Nat) → status (reference (Guard.sum partial-guard) t b c m) ≡ rule b c m
wrong = status-right (Guard.sum partial-guard) refl
