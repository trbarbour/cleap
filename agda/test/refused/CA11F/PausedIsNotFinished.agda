{-# OPTIONS --safe --cubical-compatible #-}

-- What a state reports is the search's result once it is drained, and not at a pause.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11F.PausedIsNotFinished where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Controls using (sevens)

accepted : reported (resume 3 (start 1 [] sevens)) ≡ search 1 [] sevens
accepted = agrees 3 1 [] sevens tt

refused : reported (resume 2 (start 1 [] sevens)) ≡ search 1 [] sevens
refused = agrees 2 1 [] sevens tt
