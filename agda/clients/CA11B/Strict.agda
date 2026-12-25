{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B, the strict reference: a `join` that takes both outcomes apart before it
-- gives one, and the two searches that use it. The text is that of Kics.Runtime and
-- CA10D.Trie on 24 December 2026, copied on purpose. The runtime's own `join` is out of
-- scope here, so a change to it can't change these. To Agda all these joins are equal
-- by `refl`, so no type can say that this one is strict: agda/ca11b/demand.py reads the
-- emitted code and watches it run.
module CA11B.Strict where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; Outcome; outcome; exhausted; cut; both)
open import CA10D.Trie using (Trie; leaf; at; put)

strictly : {A : Set} → Outcome A → Outcome A → Outcome A
strictly (outcome xs p) (outcome ys q) = outcome (xs ++ ys) (both p q)

strict  : {A : Set} → Nat → Decisions → Tree A → Outcome A
strictC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
strict n δ (ret v)        = outcome (v ∷ []) exhausted
strict n δ (choice i l r) = strictC (decided i δ) n δ i l r
strict n δ fail           = outcome [] exhausted
strictC (just false) n       δ i l r = strict n δ l
strictC (just true)  n       δ i l r = strict n δ r
strictC nothing      zero    δ i l r = outcome [] cut
strictC nothing      (suc n) δ i l r =
  strictly (strict n ((i , false) ∷ δ) l) (strict n ((i , true) ∷ δ) r)

strictᵗ  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
strictCᵗ : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A
strictᵗ n δ (ret v)        = outcome (v ∷ []) exhausted
strictᵗ n δ (choice i l r) = strictCᵗ (at δ i) n δ i l r
strictᵗ n δ fail           = outcome [] exhausted
strictCᵗ (just false) n       δ i l r = strictᵗ n δ l
strictCᵗ (just true)  n       δ i l r = strictᵗ n δ r
strictCᵗ nothing      zero    δ i l r = outcome [] cut
strictCᵗ nothing      (suc n) δ i l r =
  strictly (strictᵗ n (put i false δ) l) (strictᵗ n (put i true δ) r)
