{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O: a query whose second draw goes up to its first is handed over as a chain. Its
-- unknown status would be told as "cut", although the search ends.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA28O.Dependent where

open import Kics.Base
open import Kics.Runtime using (Outcome)
open import CA19F.Queries using (change-offer; bundle-offer)
open import CA27B.Chains using (an-upTo)
open import CA28O.Chains

accepted : Outcome (Nat × Nat)
accepted = ask-chain change-offer [] (change-args 2 0 0) (change-drawn 2 0 0) (an-upTo _ 0 refl , an-upTo _ 0 refl , tt) 9 3

refused : Outcome (Nat × Nat)
refused = ask-chain bundle-offer [] (change-args 2 0 0) (change-drawn 2 0 0) (an-upTo _ 2 refl , an-upTo _ 2 refl , an-upTo _ 0 refl , tt) 9 3
