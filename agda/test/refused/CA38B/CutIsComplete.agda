{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: the fuel runs out behind two guards, and the reply is said to have all rows.
-- expect: UnequalTerms
-- because: of type CA35Q.Caller.Reply
module CA38B.CutIsComplete where

open import Kics.Base
open import CA35Q.Caller using (complete; incomplete)
open import CA37Q.Caller using (ordinary)
open import CA38B.Controls

accepted : user ordinary apart-pairs 2 7 1 2 ≡ incomplete []
accepted = refl

refused : user ordinary apart-pairs 2 7 1 2 ≡ complete []
refused = refl
