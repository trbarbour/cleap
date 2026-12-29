{-# OPTIONS --safe --cubical-compatible #-}

-- A session of one question where one of another question is asked for. Only an opening gives that.
-- expect: UnequalTerms
-- because: has type Session other-code
module CA33J.OtherQuestion where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA33J.Session

open Sessions book

accepted : Session deep-code → Session deep-code
accepted S = grant short 3 S

refused : Session deep-code → Session other-code
refused S = grant short 3 S
