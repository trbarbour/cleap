{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA7, the proofs in full Cubical Agda about the very functions that
-- `Interface.Choice` defines and that clients run.
module Univalence.Choice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

import Kics.Bag as K
open import Interface.Choice
open import Univalence.Bridge

-- For any correspondence, its maps are transport along the path that univalence
-- makes of it, forward and back. These need the library's computation theorem.
forward : {A B : Type} (c : A K.≅ B) (a : A) → transport (ua (asEquiv c)) a ≡ K.to c a
forward c = uaβ (asEquiv c)

backward : {A B : Type} (c : A K.≅ B) (b : B) → transport (sym (ua (asEquiv c))) b ≡ K.from c b
backward c = ~uaβ (asEquiv c)

-- For these two encodings a variable input reduces too, without a lemma. That is
-- so because they are data types without parameters.
forward-reduces : (s : Side) → transport (ua (asEquiv straight)) s ≡ straightTo s
forward-reduces s = refl

backward-reduces : (c : Code) → transport (sym (ua (asEquiv straight))) c ≡ straightFrom c
backward-reduces c = refl

-- Closed inputs reduce to a constructor, for either conversion.
closed-straight : transport (ua (asEquiv straight)) left ≡ c0
closed-straight = refl

closed-crossed : transport (ua (asEquiv crossed)) left ≡ c1
closed-crossed = refl

-- The observation itself moves: along the straight path the one independent
-- definition is transported to the other. For branches of any type this needs
-- the branch law; `refl` is refused (test/refused/OpenObservation.agda).
Pick : Type → Type₁
Pick T = {B : Type} → T → B → B → B

moved-pick : {B : Type} (c : Code) (l r : B) → subst Pick (ua (asEquiv straight)) pickSide c l r ≡ pickCode c l r
moved-pick c0 l r = transportRefl _ ∙ transportRefl l
moved-pick c1 l r = transportRefl _ ∙ transportRefl r
