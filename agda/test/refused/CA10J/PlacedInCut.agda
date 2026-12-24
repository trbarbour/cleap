{-# OPTIONS --safe --cubical-compatible #-}

-- An answer has a place in the other search's list when that one has finished. When it
-- is cut, `placed` promises nothing. (`across` does, with a bound on the fuel.)
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10J.PlacedInCut where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to)
open import CA10J.Linked
open import CA10J.RightFirst

two : Linked
two = query (up-to 2)

in-finished : 2 ∈ answers (leftward two 1) → 2 ∈ answers (rightward two 2)
in-finished = placed two 1 2 tt

in-cut : 2 ∈ answers (leftward two 1) → 2 ∈ answers (rightward two 1)
in-cut = placed two 1 1 tt
