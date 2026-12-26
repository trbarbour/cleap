{-# OPTIONS --safe --cubical-compatible #-}

-- The session that the list store holds after a replay, given to the compressed store. A
-- checkpoint can change the store, and a session can't.
-- expect: UnequalTerms
-- because: Session Nat !=< Sessionᶜ
module CA20K.WrongStore where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA12A.Controls using (deep)
open import CA20K.Readers
open import CA20K.Stores
open import CA20K.Controls using (of)

accepted : List Nat × Sessionᶜ Nat
accepted = more-in compressed (1 answers-within 100) (replayed (stored compressed 1 deep) 1 deep (of 1))

refused : List Nat × Sessionᶜ Nat
refused = more-in compressed (1 answers-within 100) (replayed (stored list 1 deep) 1 deep (of 1))
