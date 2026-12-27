{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C: a handle for budget 99 is used where one for budget 0 is asked for. Its
-- verdict is unknown, and the right one is cut (`Controls.stale-budget`).
-- expect: UnequalTerms
-- because: 99 != 0 of type Nat
module CA25C.StaleBudget where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's)
open import CA25C.Controls using (both-indexes)
open import CA25C.Session

opened : (k : Nat) → Handle k 5 both-indexes the-sum's wider-offer [] (four 9 0 4 2)
opened k = open-session k 5 both-indexes the-sum's wider-offer [] (four 9 0 4 2)

accepted : Handle 0 5 both-indexes the-sum's wider-offer [] (four 9 0 4 2)
accepted = opened 0

wrong : Handle 0 5 both-indexes the-sum's wider-offer [] (four 9 0 4 2)
wrong = opened 99
