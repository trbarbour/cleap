{-# OPTIONS --safe --cubical-compatible --guardedness #-}

-- What runs is in the core's mode, and can't import the quotient. The stores that
-- run can.
-- expect: InfectiveImport
module CA9B.RunsQuotient where

open import CA9B.Script
open import CA9B.Quotient
