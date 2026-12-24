{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA5, the route by univalence. The correspondence of derivations and the law
-- that relates the two families make one path. Every client is then moved by one
-- transport along it.
module Univalence.ByTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Core.Glue using (Glue)

import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
open import Orders using (WentLeft; Located; Test; module ByHand)
open import Univalence.Bridge

along : {A B : Type} (c : A K.≅ B) (P : A → Type) → Σ B (P ∘ K.from c) ≡ Σ A P
along c P i = Σ (ua e i) (P ∘ ua-unglue e i)
  where e = invEquiv (asEquiv c)

-- A type with a family over it. Clients are functions of this.
Family : Type₁
Family = Σ[ D ∈ Type ] (D → Type)

-- An equivalence of the types, and one of the families above it, make a path. The
-- family in between is glued, so that it has the right ends by definition.
module _ {D E : Type} (e : D ≃ E) {F : D → Type} {G : E → Type} (h : (d : D) → F d ≃ G (equivFun e d)) where
  between : (i : I) → ua e i → Type
  between i x = Glue (G (ua-unglue e i x)) λ { (i = i0) → F x , h x ; (i = i1) → G x , idEquiv (G x) }

  familyPath : Path Family (D , F) (E , G)
  familyPath i = ua e i , between i

module _ {A B : Type} (δ : Decisions) (t : Tree A) {v : A} (u : Tree B) {w : B} (c : Corresponds δ t v u w) (k : ID) where
  families : Path Family (Derivation δ t v , WentLeft δ t k) (Derivation δ u w , WentLeft δ u k)
  families = familyPath (asEquiv (fst c)) (λ d → asEquiv (ByHand.same-left δ t u c k d))

  move : (Client : (D : Type) → (D → Type) → Type) → Client (Derivation δ t v) (WentLeft δ t k) → Client (Derivation δ u w) (WentLeft δ u k)
  move Client = subst (λ F → Client (fst F) (snd F)) families

  located : Located (Derivation δ t v) (WentLeft δ t k) → Located (Derivation δ u w) (WentLeft δ u k)
  located = move Located

  tested : Test (Derivation δ t v) (WentLeft δ t k) → Test (Derivation δ u w) (WentLeft δ u k)
  tested = move Test
