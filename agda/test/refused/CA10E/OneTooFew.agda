{-# OPTIONS --safe --cubical-compatible #-}

-- One unit less than the height is enough where a choice is met again, and not where all choices are fresh.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10E.OneTooFew where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Controls using (again; late-left)

accepted : Exhausted (status (search 1 [] again))
accepted = tt

refused : Exhausted (status (search 1 [] late-left))
refused = tt
