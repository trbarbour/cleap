{-# OPTIONS --safe --cubical-compatible --guardedness #-}

-- A client in the core's mode can't import the interface with erased theorems.
-- expect: InfectiveImport
module PlainImportsProof where

open import Univalence.Verified
