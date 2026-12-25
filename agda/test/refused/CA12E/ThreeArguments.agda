{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a match in a function of three arguments. The brief stops at two. Accepted
-- with two: CA12E.Derived.weigh°.
-- expect: GenericDocError
-- because: CA12E: only matches in functions of one or two arguments are covered
module CA12E.ThreeArguments where

open import Kics.Base
open import Link.Certify
open import CA12E.Quiet
open import CA12E.Produce
open import CA12E.Programs using (registered)

three : Nat → Nat → Nat → Nat
three a b zero    = a
three a b (suc n) = suc (three a b n)

unquoteDecl threeᴸ threeᴱ R-three = certify registered (quote three) threeᴸ threeᴱ R-three

three° : QuietFor R-three three
three° = quietly [] R-three three
