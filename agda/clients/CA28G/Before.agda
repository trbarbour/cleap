{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28G, what CA15B's `twice^` and CA24K's count were before this step: the smaller power is
-- written twice, and that is two calls. It is kept for the comparison only.
module CA28G.Before where

open import Kics.Base
open import CA13H.Language using (Problem)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (free-classes ; of-all)

two-calls^ : Nat → Nat
two-calls^ zero    = 1
two-calls^ (suc c) = two-calls^ c + two-calls^ c

two-calls-or-none : Maybe Nat → Nat
two-calls-or-none nothing  = 0
two-calls-or-none (just c) = two-calls^ c

most-tuples-before : (n k j : Nat) → Selection (k + n) j → Problem k → Nat
most-tuples-before n k j s cs = two-calls-or-none (free-classes (k + n) j s (of-all n k cs))
