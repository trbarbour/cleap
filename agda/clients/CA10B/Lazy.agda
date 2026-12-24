{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B, a control for the compiled case: the same right-first search, joined
-- by projections instead of by matching. Agda takes the two joins for the same
-- function. The compiled ones aren't: matching evaluates both outcomes first.
module CA10B.Lazy where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10B.Provider

joinᴾ : {A : Set} → Outcome A → Outcome A → Outcome A
joinᴾ a b = outcome (answers a ++ answers b) (both (status a) (status b))

same-join : {A : Set} (a b : Outcome A) → join a b ≡ joinᴾ a b
same-join a b = refl

searchᴾ  : {A : Set} → Nat → Decisions → Tree A → Outcome A
searchCᴾ : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
searchᴾ n δ (ret v)        = outcome (v ∷ []) exhausted
searchᴾ n δ (choice i l r) = searchCᴾ (decided i δ) n δ i l r
searchᴾ n δ fail           = outcome [] exhausted
searchCᴾ (just false) n       δ i l r = searchᴾ n δ l
searchCᴾ (just true)  n       δ i l r = searchᴾ n δ r
searchCᴾ nothing      zero    δ i l r = outcome [] cut
searchCᴾ nothing      (suc n) δ i l r = joinᴾ (searchᴾ n ((i , true) ∷ δ) r) (searchᴾ n ((i , false) ∷ δ) l)

same-search  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → searchᴾ n δ t ≡ searchᴿ n δ t
same-searchC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → searchCᴾ m n δ i l r ≡ searchCᴿ m n δ i l r
same-search n δ (ret _)        = refl
same-search n δ (choice i l r) = same-searchC (decided i δ) n δ i l r
same-search n δ fail           = refl
same-searchC (just false) n       δ i l r = same-search n δ l
same-searchC (just true)  n       δ i l r = same-search n δ r
same-searchC nothing      zero    δ i l r = refl
same-searchC nothing      (suc n) δ i l r =
  trans (cong (λ o → join o (searchᴾ n _ l)) (same-search n _ r)) (cong (join (searchᴿ n _ r)) (same-search n _ l))
