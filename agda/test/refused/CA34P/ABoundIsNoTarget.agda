{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P: the bound of a draw is given for the target, for all arguments.
-- expect: UnequalTerms
-- because: t != b of type Nat
module CA34P.ABoundIsNoTarget where

open import Kics.Base
open import CA30Q.Desk using (Posed ; change ; pose)
open import CA34P.Target

neighbour : (t b c : Nat) → Target (Posed.offer (pose (change t b c))) (Posed.args (pose (change t b c)))
neighbour t b c = t , refl

claim : (t b c : Nat) → Target (Posed.offer (pose (change t b c))) (Posed.args (pose (change t b c)))
claim t b c = b , refl
