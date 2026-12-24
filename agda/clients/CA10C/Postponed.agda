{-# OPTIONS --safe --cubical-compatible #-}

-- The runtime's `join` takes both outcomes apart before it gives one, so a compiled
-- search has finished before its first answer can be seen. Here the parts are taken only
-- when they are asked for. To Agda the two are equal by `refl`. A control for the
-- measurements, and no change to the runtime.
module CA10C.Postponed where

open import Kics.Base
open import Kics.Runtime

postpone : {A : Set} → Outcome A → Outcome A → Outcome A
postpone o p = outcome (answers o ++ answers p) (both (status o) (status p))

same-join : {A : Set} (o p : Outcome A) → postpone o p ≡ join o p
same-join o p = refl

postponed  : {A : Set} → Nat → Decisions → Tree A → Outcome A
postponedC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
postponed n δ (ret v)        = outcome (v ∷ []) exhausted
postponed n δ (choice i l r) = postponedC (decided i δ) n δ i l r
postponed n δ fail           = outcome [] exhausted
postponedC (just false) n       δ i l r = postponed n δ l
postponedC (just true)  n       δ i l r = postponed n δ r
postponedC nothing      zero    δ i l r = outcome [] cut
postponedC nothing      (suc n) δ i l r =
  postpone (postponed n ((i , false) ∷ δ) l) (postponed n ((i , true) ∷ δ) r)

same-search  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → postponed n δ t ≡ search n δ t
same-searchC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → postponedC m n δ i l r ≡ searchC m n δ i l r
same-search n δ (ret v)        = refl
same-search n δ (choice i l r) = same-searchC (decided i δ) n δ i l r
same-search n δ fail           = refl
same-searchC (just false) n       δ i l r = same-search n δ l
same-searchC (just true)  n       δ i l r = same-search n δ r
same-searchC nothing      zero    δ i l r = refl
same-searchC nothing      (suc n) δ i l r
  rewrite same-search n ((i , false) ∷ δ) l | same-search n ((i , true) ∷ δ) r = refl
