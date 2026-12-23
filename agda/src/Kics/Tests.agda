{-# OPTIONS --safe --cubical-compatible #-}

-- Tests that the type checker decides by NORMALISATION. Compiled execution is
-- tested separately by scripts/check.sh against expected/answers.txt.
module Kics.Tests where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift
open import Kics.Examples
open import Agda.Builtin.String using (String)

nat : (Supply → Natᴸ) → Tree Nat
nat f = observeNat (f [])

numbers : Nat → (Supply → Natᴸ) → Outcome Nat
numbers n f = search n [] (nat f)

-- The behavioural contract of TASK-CA1, in search order.
coin-ok : numbers 1 coinᴸ ≡ outcome (0 ∷ 1 ∷ []) exhausted
coin-ok = refl

shared-ok : numbers 1 sharedCoinᴸ ≡ outcome (0 ∷ 2 ∷ []) exhausted
shared-ok = refl

shared-by-call-ok : numbers 1 sharedByCallᴸ ≡ outcome (0 ∷ 2 ∷ []) exhausted
shared-by-call-ok = refl

fresh-ok : numbers 2 freshCoinsᴸ ≡ outcome (0 ∷ 1 ∷ 1 ∷ 2 ∷ []) exhausted
fresh-ok = refl

ignored-coin-ok : numbers 0 ignoredCoinᴸ ≡ outcome (1 ∷ []) exhausted
ignored-coin-ok = refl

ignored-failure-ok : numbers 0 ignoredFailureᴸ ≡ outcome (1 ∷ []) exhausted
ignored-failure-ok = refl

shared-pair-ok : search 1 [] (observePair (sharedPairᴸ [])) ≡ outcome ((0 , 0) ∷ (1 , 1) ∷ []) exhausted
shared-pair-ok = refl

contracted-ok : numbers 1 contractedᴸ ≡ outcome (0 ∷ 2 ∷ []) exhausted
contracted-ok = refl

-- Structural recursion.
recursion-ok : numbers 3 upToThreeᴸ ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
recursion-ok = refl

recursion-on-choice-ok : numbers 1 doubleRecᴸ ≡ outcome (0 ∷ 2 ∷ []) exhausted
recursion-on-choice-ok = refl

------------------------------------------------------------------------
-- A fuel cut is not absence

cut-ok : numbers 0 coinᴸ ≡ outcome [] cut
cut-ok = refl

partial-answers-ok : numbers 2 upToThreeᴸ ≡ outcome (3 ∷ 2 ∷ []) cut
partial-answers-ok = refl

-- With too little fuel the client gets no statement about absence.
cut-says-nothing : Absence (run 0 (nat coinᴸ)) ≡ ⊤
cut-says-nothing = refl

-- An exhausted empty search gives the proof itself.
failed-sum-absent : NoAnswer (nat failedSumᴸ)
failed-sum-absent = absence (run 1 (nat failedSumᴸ))

-- And the cut search above did miss an answer, so the proof could not exist.
coin-has-answer : NoAnswer (nat coinᴸ) → ⊥
coin-has-answer none = none 0 (inl refl)

------------------------------------------------------------------------
-- The generated declarations, printed for scripts/check.sh

generated : List String
generated = shown Natᴸ ∷ shown Pairᴸ ∷ shown coinᴸ ∷ shown oneᴸ ∷ shown _+ᴸ_ ∷ shown upToᴸ
  ∷ shown twiceᴸ ∷ shown doubleᴸ ∷ shown sharedCoinᴸ ∷ shown freshCoinsᴸ ∷ shown sharedByCallᴸ
  ∷ shown ignoredCoinᴸ ∷ shown ignoredFailureᴸ ∷ shown sharedPairᴸ ∷ shown doubleRecᴸ
  ∷ shown contractedᴸ ∷ shown differentBindersᴸ ∷ shown unusedFailureᴸ
  ∷ shown freshPairᴸ ∷ shown twoWayPairᴸ  ∷ shown upToThreeᴸ ∷ shown failedSumᴸ ∷ []
