{-# OPTIONS --safe --cubical-compatible #-}

-- The type of what comes back has the caller's query, not the one in the text. So a caller
-- who names `up-to 3` gets numbers and can't take them for pairs. Bounds that are swapped
-- have the same type of answers: there only the text helps (CA22B.Swapped).
-- expect: UnequalTerms
-- because: Nat !=< Σ Nat
module CA22B.OtherAnswers where

open import Kics.Base
open import CA22B.Header
open import CA22B.Reopen

accepted : Opened Nat
accepted = reopen 100 (up-to 3) (save (up-to 3) 9 5)

refused-place : Opened (Nat × Nat)
refused-place = reopen 100 (up-to 3) (save (up-to 3) 9 5)
