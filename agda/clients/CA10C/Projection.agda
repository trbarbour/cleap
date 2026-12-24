{-# OPTIONS --safe --cubical-compatible #-}

-- Without its counts the model is the runtime: for every pair of identifiers,
-- every store, every tree and every fuel, so on cuts too.
module CA10C.Projection where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10C.Count

same-comparison : (i j : ID) → snd (sameIDᶜ i j) ≡ sameID i j
same-comparison []          []          = refl
same-comparison []          (_ ∷ _)     = refl
same-comparison (false ∷ i) (false ∷ j) = same-comparison i j
same-comparison (true ∷ i)  (true ∷ j)  = same-comparison i j
same-comparison (false ∷ _) (true ∷ _)  = refl
same-comparison (true ∷ _)  (false ∷ _) = refl
same-comparison (false ∷ _) []          = refl
same-comparison (true ∷ _)  []          = refl

same-lookup : (i : ID) (δ : Decisions) → snd (decidedᶜ i δ) ≡ decided i δ
same-lookup i []            = refl
same-lookup i ((j , b) ∷ δ) with sameIDᶜ i j | sameID i j | same-comparison i j
... | _ , true  | .true  | refl = refl
... | _ , false | .false | refl = same-lookup i δ

same-search  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → snd (searchᶜ n δ t) ≡ search n δ t
same-searchC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → snd (searchCᶜ m n δ i l r) ≡ searchC m n δ i l r
same-search n δ (ret v)        = refl
same-search n δ (choice i l r) = trans (same-searchC (snd (decidedᶜ i δ)) n δ i l r)
                                       (cong (λ m → searchC m n δ i l r) (same-lookup i δ))
same-search n δ fail           = refl
same-searchC (just false) n       δ i l r = same-search n δ l
same-searchC (just true)  n       δ i l r = same-search n δ r
same-searchC nothing      zero    δ i l r = refl
same-searchC nothing      (suc n) δ i l r
  rewrite same-search n ((i , false) ∷ δ) l | same-search n ((i , true) ∷ δ) r = refl
