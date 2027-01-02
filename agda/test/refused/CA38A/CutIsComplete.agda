{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38A: the fuel runs out, and the reply is said to have all rows.
-- expect: UnequalTerms
-- because: of type CA35Q.Caller.Reply
module CA38A.CutIsComplete where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (complete; incomplete)
open import CA38A.Rule

accepted : ask-aimed 9 all-on [] (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])
accepted = refl

refused : ask-aimed 9 all-on [] (y-differs 1 ∷ []) 2 7 1 3 ≡ complete ((4 , 0) ∷ [])
refused = refl
