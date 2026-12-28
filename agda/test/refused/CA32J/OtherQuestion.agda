{-# OPTIONS --safe --cubical-compatible #-}

-- Pieces of one question on the ticket of another one.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA32J.OtherQuestion where

open import Kics.Base
open import CA30J.Controls using (seven-of-deep ; eight-of-deep)
open import CA30J.Tied
open import CA32J.Pieces

accepted : Pieces seven-of-deep
accepted = piece [] (begin seven-of-deep 0) end

refused : Pieces seven-of-deep
refused = piece [] (begin eight-of-deep 0) end
