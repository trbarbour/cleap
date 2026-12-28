{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T: the reply to the next number isn't the next answer of the search. The request has `x` first,
-- and the plan draws `y` first. After the last row they agree, and after row 1 they don't.
-- expect: UnequalTerms
-- because: false !=
module CA31T.SameOrder where

open import Kics.Base
open import CA31T.Controls

accepted : next-numbers 2 two-names [] 2 other-order 3 ≡ from (true , true , tt)
accepted = refl

refused : next-numbers 2 two-names [] 2 other-order 1 ≡ from (false , true , tt)
refused = refl
