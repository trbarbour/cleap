{-# OPTIONS --safe --cubical-compatible #-}

-- A pending item needs the decisions of its own path. With those of the left side, the choice met again is
-- followed to the wrong side.
-- expect: UnequalTerms
-- because: 2 != 3
module CA11F.LeakedDecisions where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Controls using (again)
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Controls using (module By; proper; leak)

accepted : reported (By.go proper 5 (start 1 [] again)) ≡ search 1 [] again
accepted = refl

refused : reported (By.go leak 5 (start 1 [] again)) ≡ search 1 [] again
refused = refl
