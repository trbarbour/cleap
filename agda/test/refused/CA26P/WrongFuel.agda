{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P: a handle for fuel 5 is used where one for fuel 6 is asked for. Its outcome is
-- cut, and the right one is exhausted (`Controls.wrong-fuel`).
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA26P.WrongFuel where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
open import CA26P.Session

opened : (m : Nat) → Handle 99 m wider-offer [] (four 9 0)
opened m = open-session 99 m wider-offer [] (four 9 0)

accepted : Handle 99 6 wider-offer [] (four 9 0)
accepted = opened 6

wrong : Handle 99 6 wider-offer [] (four 9 0)
wrong = opened 5
