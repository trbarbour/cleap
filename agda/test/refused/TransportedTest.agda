{-# OPTIONS --safe --cubical --guardedness #-}

-- On variables, the test that transport has moved isn't the one by hand by
-- computation. Univalence.Compare proves them equal.
-- expect: UnequalTerms
-- because: transp (λ i₁ → Derivation δ u w) i0
module TransportedTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)

import Kics.Base as K
import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
open import Orders
open import Univalence.Bridge
import Univalence.ByTransport as Transport
open import Univalence.Compare

same-test : {A B : Type} (δ : Decisions) (t : Tree A) {v : A} (u : Tree B) {w : B} (c : Corresponds δ t v u w) (k : ID) (x : Test (Derivation δ t v) (WentLeft δ t {v} k)) (d : Derivation δ u w) → Test.decide (Transport.tested δ t u c k x) d ≡ Test.decide (ByHand.tested δ t u c k x) d
same-test δ t u c k y d = refl
