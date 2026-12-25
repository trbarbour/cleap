{-# OPTIONS --safe --cubical-compatible #-}

-- Ten operations are enough on every path, and nine are not: some path has ten.
-- expect: UnequalTerms
-- because: AtMost 9 (procedure t b c fuel)
module CA14D.NineOperations where

open import Kics.Base
open import CA14D.Solver

accepted : (t b c fuel : Nat) → AtMost 10 (procedure t b c fuel)
accepted = ten

refused : (t b c fuel : Nat) → AtMost 9 (procedure t b c fuel)
refused = ten
