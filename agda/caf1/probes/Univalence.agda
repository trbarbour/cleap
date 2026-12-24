{-# OPTIONS --safe --cubical #-}
-- An ordinary Glue type at one universe level: the path from Bool to Bool that swaps its elements.
module Univalence where

open import Prelude
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_; equiv-proof)

-- Two inverse functions give an equivalence. The proof is that of `isoToIsEquiv` in the Cubical library 0.9.
module _ {ℓ} {A B : Set ℓ} (f : A → B) (g : B → A) (s : ∀ y → f (g y) ≡ y) (t : ∀ x → g (f x) ≡ x) where
  private
    module _ (y : B) (x0 x1 : A) (p0 : f x0 ≡ y) (p1 : f x1 ≡ y) where
      fill0 fill1 fill2 : I → I → A
      fill0 i j = hcomp (λ k → λ { (i = i1) → t x0 (j ∧ k) ; (i = i0) → g y ; (j = i0) → g (p0 (~ i)) }) (g (p0 (~ i)))
      fill1 i j = hcomp (λ k → λ { (i = i1) → t x1 (j ∧ k) ; (i = i0) → g y ; (j = i0) → g (p1 (~ i)) }) (g (p1 (~ i)))
      fill2 i j = hcomp (λ k → λ { (i = i1) → fill1 (j ∧ k) i1 ; (i = i0) → fill0 (j ∧ k) i1 ; (j = i0) → g y }) (g y)

      sq : I → I → A
      sq i j = hcomp (λ k → λ { (i = i1) → fill1 j (~ k) ; (i = i0) → fill0 j (~ k)
                              ; (j = i1) → t (fill2 i i1) (~ k) ; (j = i0) → g y }) (fill2 i j)

      sq1 : I → I → B
      sq1 i j = hcomp (λ k → λ { (i = i1) → s (p1 (~ j)) k ; (i = i0) → s (p0 (~ j)) k
                               ; (j = i1) → s (f (fill2 i i1)) k ; (j = i0) → s y k }) (f (sq i j))

  equivalence : A ≃ B
  equivalence .fst = f
  equivalence .snd .equiv-proof y = (g y , s y) , λ z i → fill2 y (g y) (z .fst) (s y) (z .snd) i i1
                                                          , λ j → sq1 y (g y) (z .fst) (s y) (z .snd) i (~ j)

idEquiv : ∀ {ℓ} (A : Set ℓ) → A ≃ A
idEquiv A .fst x = x
idEquiv A .snd .equiv-proof y = (y , refl) , λ z i → z .snd (~ i) , λ j → z .snd (~ i ∨ j)

swap : Bool ≡ Bool
swap i = primGlue Bool {φ = i ∨ ~ i} (λ { (i = i0) → Bool ; (i = i1) → Bool })
                                     (λ { (i = i0) → equivalence not not inverse inverse ; (i = i1) → idEquiv Bool })
  where inverse : ∀ b → not (not b) ≡ b
        inverse true  = refl
        inverse false = refl
