{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C: replies about two different fuels are combined. The type of a reply has its
-- fuel, and the two outcomes can be different.
-- expect: UnequalTerms
-- because: of type Nat
module CA27C.MixedFuels where

open import Kics.Base
open import Kics.Runtime using (search)
open import Search.Programs using (numᴸ)
open import CA19F.Client using (tree)
open import CA19F.Queries using (change-offer)
open import CA27C.Use

T : Kics.Runtime.Tree (Nat × Nat)
T = tree change-offer [] (((tt , numᴸ 0) , numᴸ 2) , numᴸ 1)

at-fuel : (k m : Nat) → Reply T m
at-fuel = asked change-offer [] (((tt , numᴸ 0) , numᴸ 2) , numᴸ 1)

accepted : Reply T 3
accepted = combine (at-fuel 2 3) (at-fuel 1 3)

wrong : Reply T 3
wrong = combine (at-fuel 2 2) (at-fuel 1 3)
