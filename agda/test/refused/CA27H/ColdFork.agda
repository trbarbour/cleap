{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H: two requests to one cold session price its blocks twice.
-- expect: UnequalTerms
-- because: 2 != 1
module CA27H.ColdFork where

open import Kics.Base
open import CA25G.Right using (occurs)
open import CA27H.Forks
open import CA27H.Controls using (cost; first; status)

accepted : occurs 0 (cost (ask first (ask status none none) none)) ≡ 1
accepted = refl

wrong : occurs 0 (cost (ask first none (ask status none none))) ≡ 1
wrong = refl
