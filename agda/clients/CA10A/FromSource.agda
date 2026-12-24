{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, providers with no tree, no fuel and no equation about a run: the source
-- meaning's own list of results, and that list reversed.
module CA10A.FromSource where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Outcome; outcome; exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Meaning.Answers using (results; results≅)
open import CA10A.Answers
open import CA10A.Provider

private
  turned : {A B : Set} → A ≅ B → B ≅ A
  turned f = iso (from f) (to f) (to-from f) (from-to f)

  injective : {A B : Set} (f : A ≅ B) (a a′ : A) → to f a ≡ to f a′ → a ≡ a′
  injective f a a′ p = trans (sym (from-to f a)) (trans (cong (from f) p) (from-to f a′))

module _ {τ : Ty} (e : Exp ∅ τ) where

  -- Here `D v` is the source's own derivations.
  reference : Answers {τ} e (outcome (results {τ} e) exhausted)
  reference = introduce (λ _ → id≅) (λ {v} → to (results≅ e v)) (λ {v} → injective (results≅ e v)) (λ _ {v} → results≅ e v) (λ _ _ → refl)

reverse : {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ one x

reverse≅ : {A : Set} {v : A} (xs : List A) → v ∈ reverse xs ≅ v ∈ xs
reverse≅ []       = id≅
reverse≅ (x ∷ xs) = ∈-++ (reverse xs) ∘≅ (reverse≅ xs ⊎≅ ∈-one) ∘≅ iso
  (λ { (inl m) → inr m ; (inr p) → inl p }) (λ { (inl p) → inr p ; (inr m) → inl m })
  (λ { (inl m) → refl ; (inr p) → refl }) (λ { (inl p) → refl ; (inr m) → refl })

module _ {τ : Ty} (e : Exp ∅ τ) where

  -- Here `D v` is the positions in another list, and only a lookup is given.
  backwards : Answers {τ} e (outcome (reverse (results {τ} e)) exhausted)
  backwards = introduce-lookup {D = λ v → v ∈ results {τ} e} (λ v → turned (results≅ e v))
    (to (reverse≅ (results {τ} e))) (injective (reverse≅ (results {τ} e)))
    (λ _ → from (reverse≅ (results {τ} e))) (λ _ → to-from (reverse≅ (results {τ} e)))
