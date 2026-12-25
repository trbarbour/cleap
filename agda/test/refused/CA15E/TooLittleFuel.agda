{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: the status is certain when there is fuel for every open unknown. Three are
-- open here, and two units aren't enough for the proof.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA15E.TooLittleFuel where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Settled
open import CA15E.Source
open import CA15E.Controls

accepted : Exhausted (status (reference-of 3 chain))
accepted = enough 3 key 3 [] (hinted key chain) (closed key chain) tt

wrong : Exhausted (status (reference-of 2 chain))
wrong = enough 3 key 2 [] (hinted key chain) (closed key chain) tt
