{-# OPTIONS --safe --cubical-compatible #-}

-- The limit is for each session. Two sessions that start from a new one have a place each, though the limit is one. On its own a session keeps to it.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA28Q.OneForTheTree where

open import Kics.Base
open import CA28Q.Controls using (one-key)
open import CA28Q.Forks

accepted : logical (sessions (fan 1 (number 0) none) one-key) ≡ 1
accepted = refl

refused : logical (sessions (fan 2 (number 0) none) one-key) ≡ 1
refused = refl
