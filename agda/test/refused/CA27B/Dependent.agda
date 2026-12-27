{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B: a query is claimed to be a chain although its second draw goes up to its first.
-- The number of that draw has choices inside, and isn't `upTo` of a numeral.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA27B.Dependent where

open import Kics.Base
open import Kics.Runtime using (left; right)
open import CA19F.Queries using (change-offer; bundle-offer)
open import CA27B.Chains
open import CA27B.Controls using (three)

accepted : Chain-offer change-offer [] (three 4 2 2)
accepted = an-upTo _ 2 refl , an-upTo _ 2 refl , tt

wrong : Chain-offer bundle-offer [] (three 2 0 0)
wrong = an-upTo _ 2 refl , an-upTo _ 2 refl , an-upTo _ 0 refl , tt
