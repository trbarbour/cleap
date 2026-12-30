{-# OPTIONS --safe --cubical-compatible #-}

-- The code 85 for rows with z first. `CA36I.Frozen.code-85` is the neighbour that is accepted, so a
-- published code can't get another meaning.
-- expect: UnequalTerms
-- because: a != c of type Nat
module CA36I.OtherCode where

open import Kics.Base
open import CA36I.Layouts

code-85 : (a c : Nat) → row-as (sum-first in-notation bare) (a , c) ≡ numeral c ++ comma ∷ numeral a
code-85 a c = refl
