{-# OPTIONS --safe --cubical-compatible #-}

-- Conditions that contradict each other leave no tuple. No free class leaves one.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA28G.ContradictionIsOne where

open import Kics.Base
open import CA13H.Language using (_≢_)
open import CA24K.Controls using (b)
open import CA28G.Once
open import CA28G.Controls

accepted : number {0} tt [] ≡ 1
accepted = refl

refused : number {0} tt (b ≢ b ∷ []) ≡ 1
refused = refl
