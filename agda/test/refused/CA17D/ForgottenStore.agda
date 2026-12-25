{-# OPTIONS --safe --cubical-compatible #-}

-- A choice that waits with an empty store has forgotten its path: the lookups differ.
-- expect: UnequalTerms
-- because: t j != nothing
module CA17D.ForgottenStore where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf)
open import CA11C.Agreement using (_≃_)
open import CA14G.Machine as L using (module Keep)
open import CA17D.Machine
open import CA17D.Same

module _ (t : Trie Bool) (δ : Decisions) (a : t ≃ δ) (i : ID) (l r : Tree Nat) where

  accepted : waits t i l r ∷ [] ∼ʷ L.waits δ i l r ∷ []
  accepted = a , refl , refl , refl , tt

  refused : waits leaf i l r ∷ [] ∼ʷ L.waits δ i l r ∷ []
  refused = a , refl , refl , refl , tt
