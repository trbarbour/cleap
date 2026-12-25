{-# OPTIONS --safe --cubical-compatible #-}

-- The outer value in the first field isn't a fresh draw there.
-- expect: UnequalTerms
-- because: != Meaning.Demand.Exp.var Meaning.Demand.Var.here of type
module CA14E.SharedForFresh where

open import Kics.Base
open import CA14E.Programs

control : Program (Apartˢ matchedᵍ) matchedApartᴸ
control = matchedApartᵗ

wrong : Program (WithXˢ matchedᵍ) matchedApartᴸ
wrong = matchedApartᵗ
