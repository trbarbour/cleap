{-# OPTIONS --safe --erased-cubical --erasure #-}

-- `flipped` is proved to be false. Compiled with the GHC backend it is true. The idea is that of issue 6990.

module Flipped where

open import Agda.Primitive.Cubical
  renaming (primIMin to infixr 20 _∧_; primINeg to infix 30 ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

open import Swap using (swap; False)
open import Unbox

-- A box holds nothing at run time, so this path need not be erased.
boxes : Path [ Bool ] [ Bool ]
boxes i = [ swap i ]

toEq : {A : Set₁} {x y : A} → Path x y → x ≡ y
toEq {x = x} p = transp (λ i → x ≡ p i) i0 refl

cast : {A B : Set} → A ≡ B → A → B
cast refl a = a

flipped : Bool
flipped = cast (unbox (toEq boxes)) true

------------------------------------------------------------------------
-- The proof

-- For every path, the cast along the unboxed equation agrees with transport along the path.
@0 agrees : {A B : Set} (p : Path A B) (a : A) → Path (cast (unbox (toEq λ i → [ p i ])) a) (transp (λ i → p i) i0 a)
agrees {A} p =
  transp (λ k → ∀ a → Path (cast (unbox (toEq λ i → [ p (i ∧ k) ])) a) (transp (λ i → p (i ∧ k)) i0 a)) i0 constant
  where
  constant : ∀ a → Path (cast (unbox (toEq λ _ → [ A ])) a) (transp (λ _ → A) i0 a)
  constant a i = hcomp (λ k → λ { (i = i0) → cast (unbox (transp (λ _ → [ A ] ≡ [ A ]) (~ k) refl)) a
                                ; (i = i1) → transp (λ _ → A) (~ k) a }) a

@0 flipped-is-false : Path flipped false
flipped-is-false = agrees swap true

answer : False
answer = record { value = flipped ; proof = flipped-is-false }
