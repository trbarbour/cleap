{-# OPTIONS --safe --cubical-compatible #-}

-- A record without an answer takes no place, and its seven visits are left out of the count.
-- expect: UnequalTerms
-- because: 14 != 7 of type Nat
module CA29M.EmptyIsFree where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Controls using (in-each-other ; second)
open import CA29M.Controls
open import CA29M.Scoped
open import CA29M.Tally

accepted : spent (events true 0 14 9 [] three empty) ≡ 14
accepted = refl

refused : spent (events true 0 14 9 [] three empty) ≡ 7
refused = refl
