{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: nothing != just
module CA39N.Missing where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import CA39N.Read

neighbour : parse (' ' ∷ ' ' ∷ []) ≡ just ([] , [] , [])
neighbour = refl

missing : parse (' ' ∷ []) ≡ just ([] , [] , [])
missing = refl
