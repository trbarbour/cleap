{-# OPTIONS --safe --erased-cubical --erasure #-}
-- Agda issue 6990: the proof that the program's Boolean is false. It is erased, as every use of univalence is here.
module I6990Proof where

open import Agda.Primitive.Cubical
  renaming (primIMin to infixr 20 _∧_; primIMax to infixr 20 _∨_; primINeg to infix 30 ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import ErasedMatch
open import I6990

-- The cast along the unboxed equation is transport along the path, for every path.
@0 agrees : {A B : Set} (p : Path A B) (a : A) → Path (cast (unbox (toEq (λ i → [ p i ]))) a) (transp (λ i → p i) i0 a)
agrees {A} p = transp (λ k → (a : A) → Path (cast (unbox (toEq (λ i → [ p (i ∧ k) ]))) a) (transp (λ i → p (i ∧ k)) i0 a)) i0 constant
  where
    constant : (a : A) → Path (cast (unbox (toEq (λ _ → [ A ]))) a) (transp (λ _ → A) i0 a)
    constant a i = hcomp (λ k → λ { (i = i0) → cast (unbox (transp (λ _ → [ A ] ≡ [ A ]) (~ k) refl)) a
                                  ; (i = i1) → transp (λ _ → A) (~ k) a }) a

-- The right-hand side computes: transport along `swap` takes true to false.
@0 is-false : Path flipped false
is-false = agrees swap true

-- The answer with its proof, in the shape of the pilot's `Univalence.Verified`: only the answer is there at run time.
record Answer : Set where
  field
    value : Bool
    @0 is : Path value false

answer : Answer
answer = record { value = flipped ; is = is-false }
