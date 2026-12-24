{-# OPTIONS --safe --cubical-compatible #-}

-- The library's `derive` knows calls of up to two arguments. The same call by `derive-any`.
-- expect: GenericDocError
-- because: a call with more than two arguments
module CA12F.LibraryArity where

open import Link.Places using (TranslatesFor)
open import Link.Derive using (derive)
open import CA12F.Derive using (derive-any)
open import CA12F.Programs

control : TranslatesFor registered turned
control = derive-any certificates registered turned

wrong : TranslatesFor registered turned
wrong = derive certificates registered turned
