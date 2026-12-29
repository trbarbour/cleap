{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D: everything is solved, but the second class has a plane that crosses the two others in it.
-- The verdict names them instead of a number.
-- expect: UnequalTerms
-- because: nothing != just 58
module CA33D.WrongClasses where

open import Kics.Base
open import CA33D.Classes
open import CA33D.Controls

accepted : number-of (said directions planes (needed directions)) ≡ just 58
accepted = refl

refused : number-of (said wrong-directions planes (needed directions)) ≡ just 58
refused = refl
