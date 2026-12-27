{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: a handle of the improved client for fuel 5 is used where one for fuel 6 is
-- asked for. It tells nothing of the status, and the right one tells that the search ends.
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA29B.WrongFuel where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
open import CA29B.Session

opened : (m : Nat) → Handle improved 99 m wider-offer [] (four 4 3)
opened m = open-session improved 99 m wider-offer [] (four 4 3)

accepted : Handle improved 99 6 wider-offer [] (four 4 3)
accepted = opened 6

wrong : Handle improved 99 6 wider-offer [] (four 4 3)
wrong = opened 5
