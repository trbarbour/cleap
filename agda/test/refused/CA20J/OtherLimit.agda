{-# OPTIONS --safe --cubical-compatible #-}

-- A checkpoint for the first limit 1, used with the first limit 2. The number would do for
-- both, so the type has the limit, and the tree.
-- expect: UnequalTerms
-- because: 1 !=< 2
module CA20J.OtherLimit where

open import Kics.Base
open import CA11J.Rounds
open import CA17A.Controls using (split)
open import CA20J.Checkpoint

with-1 : Checkpoint 1 split
with-1 = checkpoint 1 split (1 answers-within 100 ∷ [])

accepted : List Nat × Session Nat
accepted = replay-all {first = 1} {t = split} with-1

refused : List Nat × Session Nat
refused = replay-all {first = 2} {t = split} with-1
