{-# OPTIONS --safe --cubical-compatible #-}

-- The left-first certificate isn't one for the right-first run of a program that isn't
-- known. Each search has to bring its own.
-- expect: UnequalTerms
-- because: CA10B.Provider.searchᴿ n [] (shape p) of type
module CA10J.WrongSide where

open import Kics.Base
open import CA10A.Answers
open import CA10J.Linked
open import CA10J.RightFirst

its-own : (p : Linked) (n : Nat) → Answers {ty p} (source p) (rightward p n)
its-own p n = right-first p n

the-other's : (p : Linked) (n : Nat) → Answers {ty p} (source p) (rightward p n)
the-other's p n = left-first p n
