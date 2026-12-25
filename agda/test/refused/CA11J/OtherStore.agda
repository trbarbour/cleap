{-# OPTIONS --safe --cubical-compatible #-}

-- A session that began with one store can't go on with the other. The twin, which stays
-- with its store, is accepted.
-- expect: UnequalTerms
-- because: CA11J.Rounds.Session Nat !=< Sessionᶜ
module CA11J.OtherStore where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores

same-store : List Nat × SessionIn compressed Nat
same-store = more-in compressed (1 answers-within 9) (by-rounds-in compressed 0 (ret 7))

other-store : List Nat × SessionIn compressed Nat
other-store = more-in compressed (1 answers-within 9) (by-rounds-in list 0 (ret 7))
