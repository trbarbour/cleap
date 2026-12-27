{-# OPTIONS --safe --cubical-compatible #-}

-- A fork that isn't charged for the places it shares: the pool says that three are held, and there are six. Before the fork both numbers are right.
-- expect: UnequalTerms
-- because: 6 != 3 of type Nat
module CA29I.ForksForFree where

open import Kics.Base
open import CA29I.Controls using (one-asked ; free-fork)
open import CA29I.Pool using (Pool)
open import CA29I.Within using (held-in)

accepted : held-in (Pool.sessions one-asked) ≡ 3
accepted = refl

refused : held-in (Pool.sessions (free-fork 0 one-asked)) ≡ 3
refused = refl
