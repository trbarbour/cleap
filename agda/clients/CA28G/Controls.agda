{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28G, closed cases with numbers written by hand, and wrong powers refuted. The large
-- cases would not end with two calls. No large number is written out.
module CA28G.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15B.Count using (twice^)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (most-tuples)
open import CA24K.Controls using (⟪_,_⟫ ; a ; b ; c ; oldest-first ; chain)
open import CA28G.Before
open import CA28G.Once

small : (power-of 0 ≡ 1) × (power-of 1 ≡ 2) × (power-of 10 ≡ 1024) × (twice^ 10 ≡ 1024)
small = refl , refl , refl , refl

-- The caller's three names, no common bit
number number-before : {j : Nat} → Selection 3 j → Problem 3 → Nat
number        {j} s cs = most-tuples-once 0 3 j s cs
number-before {j} s cs = most-tuples-before 0 3 j s cs

-- No class is one tuple. A contradiction is none.
no-class : (number {0} tt [] ≡ 1) × (number ⟪ a , c ⟫ (a is true ∷ c is false ∷ []) ≡ 1)
no-class = refl , refl

contradictory : (number ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ a ≢ c ∷ []) ≡ 0) × (number-before ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ a ≢ c ∷ []) ≡ 0) × (number {0} tt (b ≢ b ∷ []) ≡ 0)
contradictory = refl , refl , refl

some-classes : (number ⟪ a , c ⟫ [] ≡ 4) × (number ⟪ a , c ⟫ (a ≐ c ∷ []) ≡ 2) × (number ⟪ a , a ⟫ [] ≡ 2)
some-classes = refl , refl , refl

-- 64 names without a condition, and the same names all equal
unconstrained : (most-tuples-once 0 64 64 (oldest-first 64) [] ≡ power-of 32 * power-of 32) × (most-tuples-once 0 64 64 (oldest-first 64) (chain 63) ≡ 2)
unconstrained = refl , refl

large : power-of 1000 ≡ power-of 500 * power-of 500
large = refl

-- CA15B's and CA24K's own, since they make one call
shared-too : (twice^ 1000 ≡ twice^ 500 * twice^ 500) × (most-tuples 0 64 64 (oldest-first 64) [] ≡ twice^ 32 * twice^ 32)
shared-too = refl , refl

additions : (additions-two-calls 10 ≡ 1023) × (additions-power-of 10 ≡ 10)
additions = refl , refl

------------------------------------------------------------------------
-- Wrong: the shorter sum that adds 2 each time, and a contradiction read as no class

adds-two : Nat → Nat
adds-two zero    = 1
adds-two (suc c) = 2 + adds-two c

none-is-one : Maybe Nat → Nat
none-is-one nothing  = 1
none-is-one (just c) = power-of c

noticed : (adds-two 2 ≡ 5) × (power-of 2 ≡ 4) × (none-is-one nothing ≡ 1) × (power-or-none nothing ≡ 0)
noticed = refl , refl , refl , refl

Is-the-power : (Nat → Nat) → Set
Is-the-power f = (c : Nat) → f c ≡ twice^ c

not-adds-two : Is-the-power adds-two → ⊥
not-adds-two h with h 1
... | ()
