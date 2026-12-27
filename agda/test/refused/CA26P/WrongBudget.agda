{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P: a handle for the solver budget 99 is used where one for 0 is asked for. It
-- tells nothing of the status, and the right one tells cut (`Controls.wrong-budget`).
-- expect: UnequalTerms
-- because: 99 != 0 of type Nat
module CA26P.WrongBudget where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
open import CA26P.Session

opened : (k : Nat) → Handle k 5 wider-offer [] (four 9 0)
opened k = open-session k 5 wider-offer [] (four 9 0)

accepted : Handle 0 5 wider-offer [] (four 9 0)
accepted = opened 0

wrong : Handle 0 5 wider-offer [] (four 9 0)
wrong = opened 99
