{-# OPTIONS --safe --cubical-compatible #-}

-- A row whose two positions of the key `b` differ has no path.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18D.InconsistentRow where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : Derivation [] (program 3 back [] row) ⟦ true , false , true ⟧
accepted = its-path

refused : Derivation [] (program 3 back [] row) ⟦ true , false , false ⟧
refused = its-path
