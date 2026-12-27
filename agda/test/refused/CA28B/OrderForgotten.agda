{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B: the two lists have the same keys here, and it is claimed that they lose the
-- status at the same budget. They have them in another order.
-- expect: UnequalTerms
-- because: 3 != 2
module CA28B.OrderForgotten where

open import Kics.Base
open import CA19F.Package using (route)
open import CA20F.Use using (all-draws)
open import CA25A.Controls using (given)
open import CA25A.Queries using (early-offer; late-offer)
open import CA28B.Use

accepted : first-loss halving draws all-draws 1 (route early-offer [] (given 1 2 2)) ≡ first-loss halving the-sum all-draws 1 (route early-offer [] (given 1 2 2))
accepted = refl

wrong : first-loss halving draws all-draws 1 (route late-offer [] (given 1 2 2)) ≡ first-loss halving the-sum all-draws 1 (route late-offer [] (given 1 2 2))
wrong = refl
