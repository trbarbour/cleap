{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B: the strict reference returns the runtime's outcome, from every state that
-- it is started in. It is apart from CA11B.Agreement so that CA10J's modules can use it
-- if they are given the reference in place of the runtime (agda/ca11b/1-freeze.patch).
module CA11B.Reference where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime
open import CA10D.Trie using (Trie; at)
open import CA10D.Agreement using (_≃_; left-successor; right-successor)
open import CA11B.Strict

as-runtime : {A : Set} (o p : Outcome A) → strictly o p ≡ join o p
as-runtime o p = refl

private
  sides : {A : Set} {a b c d : Outcome A} → a ≡ b → c ≡ d → strictly a c ≡ join b d
  sides refl refl = refl

strict-same  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → strict n δ t ≡ search n δ t
strict-sameC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → strictC m n δ i l r ≡ searchC m n δ i l r
strict-same n δ (ret v)        = refl
strict-same n δ (choice i l r) = strict-sameC (decided i δ) n δ i l r
strict-same n δ fail           = refl
strict-sameC (just false) n       δ i l r = strict-same n δ l
strict-sameC (just true)  n       δ i l r = strict-same n δ r
strict-sameC nothing      zero    δ i l r = refl
strict-sameC nothing      (suc n) δ i l r = sides (strict-same n _ l) (strict-same n _ r)

strictᵗ-same  : {A : Set} (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) → strictᵗ n t x ≡ search n δ x
strictᵗ-sameC : {A : Set} (m : Maybe Bool) (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A)
              → strictCᵗ m n t i l r ≡ searchC m n δ i l r
strictᵗ-same n s (ret v) = refl
strictᵗ-same n s fail    = refl
strictᵗ-same n {t} {δ} s (choice i l r) =
  trans (cong (λ m → strictCᵗ m n t i l r) (s i)) (strictᵗ-sameC (decided i δ) n s i l r)
strictᵗ-sameC (just false) n       s i l r = strictᵗ-same n s l
strictᵗ-sameC (just true)  n       s i l r = strictᵗ-same n s r
strictᵗ-sameC nothing      zero    s i l r = refl
strictᵗ-sameC nothing      (suc n) s i l r =
  sides (strictᵗ-same n (left-successor s i) l) (strictᵗ-same n (right-successor s i) r)
