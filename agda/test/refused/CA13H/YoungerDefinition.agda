{-# OPTIONS --safe --cubical-compatible #-}

-- An unknown is defined by older ones only. So two can't be defined by each other, and
-- hiding the newest loses nothing.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA13H.YoungerDefinition where

open import Kics.Base
open import CA13H.Store

accepted : Store 2
accepted = (tt , nothing) , just (false , just (inl tt))

refused : Store 2
refused = (tt , just (false , just tt)) , nothing
