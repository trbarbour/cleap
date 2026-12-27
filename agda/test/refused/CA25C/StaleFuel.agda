{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C: a handle for fuel 5 is used where one for fuel 6 is asked for. Its outcome is
-- cut, and the right one is exhausted (`Controls.stale-fuel`).
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA25C.StaleFuel where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's)
open import CA25C.Controls using (both-indexes)
open import CA25C.Session

opened : (m : Nat) → Handle 99 m both-indexes the-sum's wider-offer [] (four 9 0 4 2)
opened m = open-session 99 m both-indexes the-sum's wider-offer [] (four 9 0 4 2)

accepted : Handle 99 6 both-indexes the-sum's wider-offer [] (four 9 0 4 2)
accepted = opened 6

wrong : Handle 99 6 both-indexes the-sum's wider-offer [] (four 9 0 4 2)
wrong = opened 5
