{-# OPTIONS --safe --cubical-compatible #-}

-- A guard that reads no field still needs the pair. Failing fields don't matter to it,
-- and a failure before the pair does.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA14E.PairLeftOut where

open import Kics.Base
open import CA14E.Programs
open import CA14E.Cases

control : answers-of keepHollowᴸ ≡ (1 , 1 , 0)
control = refl

wrong : answers-of keepNoPairᴸ ≡ (1 , 1 , 0)
wrong = refl
