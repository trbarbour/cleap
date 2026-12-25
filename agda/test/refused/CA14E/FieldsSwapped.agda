{-# OPTIONS --safe --cubical-compatible #-}

-- The two fields have one type, and each has its own place. The answers for two coins
-- don't tell the two arms apart.
-- expect: UnequalTerms
-- because: there here != here of type Var
module CA14E.FieldsSwapped where

open import Kics.Base
open import Meaning.Demand
open import Kics.Examples using (coinᴱ)
open import CA12G.Source
open import CA14E.Scope
open import CA14E.Programs
import CA14E.Expected as Hand

with-arm : Hand.Arm → Scoped ∅ nat
with-arm b = binding (call coinᴱ ε) (matching (apartᴱ of-pair b))

control : Program (with-arm Hand.matched) matchedApartᴸ
control = matchedApartᵗ

wrong : Program (with-arm Hand.matchedSecond) matchedApartᴸ
wrong = matchedApartᵗ
