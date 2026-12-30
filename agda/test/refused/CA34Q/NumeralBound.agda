{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: the initial bound taken for the bound of y's draw. x's draw has it, y's doesn't.
-- expect: UnequalTerms
-- because: != Kics.Types.Natᴸ.sucᴸ (numᴸ 1)
module CA34Q.NumeralBound where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (numᴸ)
open import CA34B.Sites
open import CA34Q.Mapped

accepted : (s : Supply) → bound (site-x s 2 7 0) ≡ numᴸ 2
accepted s = refl

refused : (s : Supply) → bound (site-y s 2 7 0) ≡ numᴸ 2
refused s = refl
