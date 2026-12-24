{-# OPTIONS --safe --cubical-compatible #-}

-- The result is final after exhaustion only. After a cut the premise has no proof.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10E.StableAfterCut where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Fuel
open import CA10E.Controls using (late-left)

accepted : search 2 [] late-left ≡ search 9 [] late-left
accepted = stable [] late-left 2 9 tt tt

refused : search 1 [] late-left ≡ search 9 [] late-left
refused = stable [] late-left 1 9 tt tt
