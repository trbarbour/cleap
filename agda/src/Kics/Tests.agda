{-# OPTIONS --safe --cubical-compatible #-}

-- Tests that the type checker decides by NORMALISATION. Compiled execution is
-- tested separately by scripts/check.sh against expected/answers.txt.
module Kics.Tests where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift
open import Kics.Examples
open import Link.Certify using (shownLinks)
-- In scope only so that the source terms are printed with short names.
open import Meaning.Demand using (Val; Ty; nat; _⊗_; ∅; _▸_; here; there; Exp;
  var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; rec; ε; _▹_)
open import Agda.Builtin.String using (String)

natTree : (Supply → Natᴸ) → Tree Nat
natTree f = observeNat (f [])

numbers : Nat → (Supply → Natᴸ) → Outcome Nat
numbers n f = search n [] (natTree f)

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
cut-says-nothing : Absence (run 0 (natTree coinᴸ)) ≡ ⊤
cut-says-nothing = refl

-- An exhausted empty search gives the proof itself.
failed-sum-absent : NoAnswer (natTree failedSumᴸ)
failed-sum-absent = absence (run 1 (natTree failedSumᴸ))

-- And the cut search above did miss an answer, so the proof could not exist.
coin-has-answer : NoAnswer (natTree coinᴸ) → ⊥
coin-has-answer none = none 0 (inl refl)

------------------------------------------------------------------------
-- The generated declarations, printed for scripts/check.sh

generated : List String
generated = shown Natᴸ ∷ shown Pairᴸ ∷ shown coinᴸ ∷ shown oneᴸ ∷ shown _+ᴸ_ ∷ shown upToᴸ
  ∷ shown twiceᴸ ∷ shown doubleᴸ ∷ shown sharedCoinᴸ ∷ shown freshCoinsᴸ ∷ shown sharedByCallᴸ
  ∷ shown ignoredCoinᴸ ∷ shown ignoredFailureᴸ ∷ shown sharedPairᴸ ∷ shown doubleRecᴸ
  ∷ shown contractedᴸ ∷ shown differentBindersᴸ ∷ shown unusedFailureᴸ
  ∷ shown freshPairᴸ ∷ shown twoWayPairᴸ  ∷ shown upToThreeᴸ ∷ shown failedSumᴸ
  ∷ shown sharedᴸ ∷ shown sharedOnceᴸ ∷ shown weighᴸ ∷ shown weighedᴸ ∷ shown letFreshᴸ ∷ shown boundFreshᴸ
  ∷ shown orderedPairᴸ ∷ shown againᴸ ∷ shown otherᴸ ∷ shown againAloneᴸ ∷ shown otherAloneᴸ ∷ shown withAgainᴸ ∷ shown withOtherᴸ
  ∷ shown withDoubleᴸ ∷ shown twoOthersᴸ ∷ shown isZeroᴸ ∷ shown sucFailureᴸ ∷ shown zeroTestᴸ ∷ shown failedTestᴸ
  ∷ shown upToTwoᴸ ∷ shown upToFailedᴸ ∷ shown sharedTwiceᴸ ∷ shown rankedᴸ ∷ shown rankedLastᴸ
  ∷ shown slotsᴸ ∷ shown slottedᴸ ∷ shown outerOfTwoᴸ ∷ shown innerOfTwoᴸ ∷ shown reboundᴸ ∷ shown observeNat ∷ shown observePair ∷ []

-- The source terms read from the declarations, and which names belong together.
sourceTerms : List String
sourceTerms = shown +ᴱ ∷ shown coinᴱ ∷ shown oneᴱ ∷ shown upToᴱ ∷ shown twiceᴱ ∷ shown doubleᴱ
  ∷ shown sharedCoinᴱ ∷ shown freshCoinsᴱ ∷ shown sharedByCallᴱ ∷ shown ignoredCoinᴱ ∷ shown ignoredFailureᴱ ∷ shown sharedPairᴱ
  ∷ shown doubleRecᴱ ∷ shown contractedᴱ ∷ shown upToThreeᴱ ∷ shown differentBindersᴱ ∷ shown failedSumᴱ ∷ shown unusedFailureᴱ
  ∷ shown freshPairᴱ ∷ shown twoWayPairᴱ ∷ shown sharedᴱ ∷ shown sharedOnceᴱ ∷ shown weighᴱ ∷ shown weighedᴱ
  ∷ shown letFreshᴱ ∷ shown boundFreshᴱ ∷ shown orderedPairᴱ
  ∷ shown againᴱ ∷ shown otherᴱ ∷ shown againAloneᴱ ∷ shown otherAloneᴱ ∷ shown withAgainᴱ ∷ shown withOtherᴱ
  ∷ shown withDoubleᴱ ∷ shown twoOthersᴱ ∷ shown isZeroᴱ ∷ shown sucFailureᴱ ∷ shown zeroTestᴱ ∷ shown failedTestᴱ
  ∷ shown upToTwoᴱ ∷ shown upToFailedᴱ ∷ shown sharedTwiceᴱ ∷ shown rankedᴱ ∷ shown rankedLastᴱ
  ∷ shown slotsᴱ ∷ shown slottedᴱ ∷ shown outerOfTwoᴱ ∷ shown innerOfTwoᴱ ∷ shown reboundᴱ ∷ []

associations : String
associations = shownLinks links
