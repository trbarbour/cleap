{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a step without a choice in its text, which calls a function that chooses.
-- CA12E.Meaning proves that no certificate could be given. Accepted for a callee that
-- doesn't choose: CA12E.Derived.throughAgain°.
-- expect: GenericDocError
-- because: CA12E: Kics.Examples.otherᴱ is called where nothing may choose, and no certificate that it is quiet is given
module CA12E.IndirectChoice where

open import Kics.Base
open import Link.Places
open import CA12E.Produce
open import CA12E.Programs
open import CA12E.Derived

indirect : TranslatesFor registered throughOther
indirect = stepwise library [] registered throughOther
