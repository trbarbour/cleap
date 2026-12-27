{-# OPTIONS --safe --cubical-compatible #-}

-- A client of Saved.Funded that forgets that a move can be declined.
-- expect: CoverageIssue
-- because: forgets (declined number credit)
module Saved.DeclinedForgotten where

open import Kics.Base
open import Saved.Funded

accepted : Seen Nat → Bool
accepted (passed _)     = true
accepted (declined _ _) = false

forgets : Seen Nat → Bool
forgets (passed _) = true
