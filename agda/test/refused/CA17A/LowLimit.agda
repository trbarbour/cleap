{-# OPTIONS --safe --cubical-compatible #-}

-- A first limit gives the depth-first order only if it is enough for the whole tree. Here that takes 3.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA17A.LowLimit where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Controls using (deep)
open import CA17A.Order

-- Accepted, with first limit 3.
accepted : returned [] deep 3 (steps 1) ≡ successes [] deep
accepted = one-high-limit [] deep 3 1 tt

refused : returned [] deep 2 (steps 1) ≡ successes [] deep
refused = one-high-limit [] deep 2 1 tt
