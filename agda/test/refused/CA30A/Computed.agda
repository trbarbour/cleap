{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A: a draw that is computed from an earlier one. The evidence asks for more than
-- the theorem needs here, and it is refused all the same.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA30A.Computed where

open import Kics.Base
open import Meaning.Demand using (∅; _▸_; nat)
open import Link.Read using (Envᴸ)
open import Search.Programs using (numᴸ)
open import CA19F.Certified
open import CA19F.Queries using (weighed-offer)

none one : Envᴸ (∅ ▸ nat ▸ nat)
none = (tt , numᴸ 0) , numᴸ 5
one = (tt , numᴸ 1) , numᴸ 5

-- Without a choice in `x` the computed number is a numeral.
accepted : Chain-offer weighed-offer [] none
accepted = an-upTo _ 0 refl , a-numeral _ refl , tt

refused : Chain-offer weighed-offer [] one
refused = an-upTo _ 1 refl , a-numeral _ refl , tt
