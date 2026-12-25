{-# OPTIONS --safe --cubical-compatible #-}

-- Two positions share an open key. One unit is short for the length, and not for the keys.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA18D.LengthAsCost where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : search 0 [] (program 2 (a , a , tt) [] row) ≡ outcome [] cut
accepted = short 2 [] (a , a , tt) [] row 0 tt

refused : search 1 [] (program 2 (a , a , tt) [] row) ≡ outcome [] cut
refused = short 2 [] (a , a , tt) [] row 1 tt
