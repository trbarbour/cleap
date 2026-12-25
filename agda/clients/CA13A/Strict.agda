{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the strict reference: a `join` that takes both outcomes apart before it gives one, and the search
-- that uses it, with the list of decisions. The text is that of Kics.Runtime at #500, copied on purpose. The
-- runtime's own `join` isn't in scope, so a change to it can't change this. To Agda the joins are equal by `refl`.
-- That this one is strict when compiled is read off the emitted code by agda/ca13a/stream.py.
module CA13A.Strict where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; Outcome; outcome; exhausted; cut; both)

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
