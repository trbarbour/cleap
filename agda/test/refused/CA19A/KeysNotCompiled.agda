{-# OPTIONS --safe --cubical-compatible #-}

-- CA15A's solver sees the program's guards only. For an undecided word of different keys that is enough, and not here.
-- expect: UnequalTerms
-- because: by-store 2 differ
module CA19A.KeysNotCompiled where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA15A.Solve using (by-store)
open import CA19A.Controls

accepted : answers (search 2 [] (program 2 (a , b , tt) differ whole)) ≡ by-store 2 differ
accepted = refl

refused : answers (search 2 [] (program 2 twice differ whole)) ≡ by-store 2 differ
refused = refl
