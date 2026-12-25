{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H: the rows of bits that CA13H and CA15C use. A fresh bit is free, for any
-- constraints, so it doubles every count, in both of CA15C's exact solvers.
module CA18H.Rows where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; _≅_; unique; cong)
open import CA13H.Language
open import CA13H.Enumerate using (models)
open import CA15C.Signature
open import CA15C.Booleans
open import CA15C.Finite using (size; val-discrete)
open import CA15C.Aged using (aged; aged-counts)
import CA15C.Table
open import CA18H.Lists
import CA18H.Extension
import CA18H.Counting

bit-same : Discrete Bool
bit-same true  true  = yes refl
bit-same false false = yes refl
bit-same true  false = no λ ()
bit-same false true  = no λ ()

both-bits : Every Bool
both-bits = record { list = true ∷ false ∷ [] ; all = all′ ; once = once′ }
  where
  all′ : (b : Bool) → b ∈ (true ∷ false ∷ [])
  all′ true  = inl refl
  all′ false = inr (inl refl)
  once′ : (b : Bool) (p q : b ∈ (true ∷ false ∷ [])) → p ≡ q
  once′ true  (inl p)       (inl q)       = cong inl (unique bit-same p q)
  once′ true  (inr (inl ())) _
  once′ true  (inr (inr ())) _
  once′ true  (inl _)       (inr (inl ()))
  once′ true  (inl _)       (inr (inr ()))
  once′ false (inl ())      _
  once′ false (inr (inl p)) (inr (inl q)) = cong (λ e → inr (inl e)) (unique bit-same p q)
  once′ false (inr (inl _)) (inl ())
  once′ false (inr (inl _)) (inr (inr ()))
  once′ false (inr (inr ())) _

module _ (Con : Nat → Set) (Sat : (n : Nat) → Val n → Con n → Set) where
  open CA18H.Extension (bits Con Sat)

  -- Both laws hold by computation: a longer row is a row and a bit.
  bits-read : Read
  bits-read = record { newest = λ n ω → snd ω ; newest-add = λ n ρ b → refl ; rebuilt = λ n ω → refl }

  bits-free : Free
  bits-free = read-free bits-read

  -- Rows can be compared, so here the bits correspond to the pairs of a row and its witness.
  bits-pairs : (n : Nat) (ρ : Val n) → Bool ≅ Child n ρ
  bits-pairs n = free-pairs bits-free n (val-discrete n)

  -- So any solver for any constraints on bits doubles its count with a fresh bit.
  doubles : (D : Domain (bits Con Sat)) (n : Nat) (σ : Domain.Store D n) {m : Nat}
          → Counts (bits Con Sat) D n σ m → Counts (bits Con Sat) D (suc n) (Domain.fresh D n σ) (m * 2)
  doubles D n σ = CA18H.Counting.fresh-count (bits Con Sat) D bits-free both-bits val-discrete n σ

------------------------------------------------------------------------
-- The two exact solvers of CA15C

tabled : Domain Atoms
tabled = CA15C.Table.table Atom Sat sat?

-- CA13H's own number for the store agrees, since a store has one number.
aged-doubles : (n : Nat) (σ : Domain.Store aged n)
             → fst (aged-counts (suc n) (Domain.fresh aged n σ)) ≡ fst (aged-counts n σ) * 2
aged-doubles n σ = one-number Atoms aged (suc n) (Domain.fresh aged n σ) (snd (aged-counts (suc n) (Domain.fresh aged n σ)))
  (doubles Atom Sat aged n σ (snd (aged-counts n σ)))
