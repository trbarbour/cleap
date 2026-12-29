{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P: a query with a target of 3 is said to have one of 2.
-- expect: UnequalTerms
-- because: != Kics.Types.Natᴸ.zeroᴸ of type
module CA34P.AnotherNumber where

open import Kics.Base
open import CA30Q.Desk using (Posed ; change ; pose)
open import CA34P.Target

neighbour : Target (Posed.offer (pose (change 3 1 1))) (Posed.args (pose (change 3 1 1)))
neighbour = 3 , refl

claim : Target (Posed.offer (pose (change 3 1 1))) (Posed.args (pose (change 3 1 1)))
claim = 2 , refl
