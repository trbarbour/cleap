{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA5, the library's route: an equivalence of dependent sums that is proved
-- there without univalence. The statement is that of Link.Along.
module Univalence.ByLibrary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (Σ-cong-iso; Σ-cong-iso-fst)

import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
open import Orders using (WentLeft; Located; module ByHand)
open import Univalence.Bridge

along : {A B : Type} (c : A K.≅ B) (P : A → Type) → Iso (Σ B (P ∘ K.from c)) (Σ A P)
along c P = Σ-cong-iso-fst {B = P} (invIso (asIso c))

-- The first client. The second one is a record of functions into and out of the
-- family, for which the library has no ready equivalence: there this route is the
-- one by hand.
module _ {A B : Type} (δ : Decisions) (t : Tree A) {v : A} (u : Tree B) {w : B} (c : Corresponds δ t v u w) (k : ID) where
  located : Iso (Located (Derivation δ t v) (WentLeft δ t k)) (Located (Derivation δ u w) (WentLeft δ u k))
  located = Σ-cong-iso (asIso (fst c)) (λ d → asIso (ByHand.same-left δ t u c k d))
