{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E: the exclusive or of three rows, bit by bit, and that the tuples of one of CA27F's blocks
-- are closed under it. The names of a block are more than those it shows. If three tuples are shown, each
-- has a row of all names behind it. The three rows together make a fourth one, with a value for each
-- hidden name, and it satisfies each condition that the three satisfy:
--
--   x is b     b + b + b is b
--   x ≐ y      three equations are added
--   x ≢ y      three reversals add up to one. With two or four rows they would cancel.
--
-- This is about the image of one block. A union of two blocks need not be closed (CA34E.Controls).
module CA34E.Closed where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13H.Store using (not)
open import CA13H.Language using (Val ; Var ; look ; Atom ; _is_ ; _≐_ ; _≢_ ; Sat ; Problem ; All)
open import CA21J.Tuples using (Selection ; picked)
open import CA27F.Exact using (Shows)
open import CA27F.Union using (Block ; block)

------------------------------------------------------------------------
-- 1. Bits

plus : Bool → Bool → Bool
plus true  b = not b
plus false b = b

odd : Bool → Bool → Bool → Bool
odd a b c = plus a (plus b c)

private
  odd-same : (b : Bool) → odd b b b ≡ b
  odd-same true  = refl
  odd-same false = refl

  odd-not : (a b c : Bool) → odd (not a) (not b) (not c) ≡ not (odd a b c)
  odd-not true  true  true  = refl
  odd-not true  true  false = refl
  odd-not true  false true  = refl
  odd-not true  false false = refl
  odd-not false true  true  = refl
  odd-not false true  false = refl
  odd-not false false true  = refl
  odd-not false false false = refl

  odd-first : (a b c : Bool) → odd b c (odd a b c) ≡ a
  odd-first true  true  true  = refl
  odd-first true  true  false = refl
  odd-first true  false true  = refl
  odd-first true  false false = refl
  odd-first false true  true  = refl
  odd-first false true  false = refl
  odd-first false false true  = refl
  odd-first false false false = refl

  odd-swap : (a b c : Bool) → odd a b c ≡ odd b a c
  odd-swap true  true  c     = refl
  odd-swap true  false c     = refl
  odd-swap false true  c     = refl
  odd-swap false false c     = refl

  odd-later : (a b c : Bool) → odd a b c ≡ odd a c b
  odd-later a true  true  = refl
  odd-later a true  false = refl
  odd-later a false true  = refl
  odd-later a false false = refl

  odd-cong : {a a′ b b′ c c′ : Bool} → a ≡ a′ → b ≡ b′ → c ≡ c′ → odd a b c ≡ odd a′ b′ c′
  odd-cong refl refl refl = refl

  -- Different bits are each other's reversal.
  other : (a b : Bool) → (a ≡ b → ⊥) → a ≡ not b
  other true  true  n = ⊥-elim (n refl)
  other true  false n = refl
  other false true  n = refl
  other false false n = ⊥-elim (n refl)

  not-its-own : (b : Bool) → not b ≡ b → ⊥
  not-its-own true  ()
  not-its-own false ()

------------------------------------------------------------------------
-- 2. Rows

third : (n : Nat) → Val n → Val n → Val n → Val n
third zero    _       _       _       = tt
third (suc n) (ρ , a) (σ , b) (τ , c) = third n ρ σ τ , odd a b c

private
  pair : {n : Nat} {v v′ : Val n} {b b′ : Bool} → v ≡ v′ → b ≡ b′ → _≡_ {A = Val (suc n)} (v , b) (v′ , b′)
  pair refl refl = refl

-- Any one of the three is made from the fourth and the other two.
third-first : (n : Nat) (ρ σ τ : Val n) → third n σ τ (third n ρ σ τ) ≡ ρ
third-first zero    _       _       _       = refl
third-first (suc n) (ρ , a) (σ , b) (τ , c) = pair (third-first n ρ σ τ) (odd-first a b c)

third-swap : (n : Nat) (ρ σ τ : Val n) → third n ρ σ τ ≡ third n σ ρ τ
third-swap zero    _       _       _       = refl
third-swap (suc n) (ρ , a) (σ , b) (τ , c) = pair (third-swap n ρ σ τ) (odd-swap a b c)

third-later : (n : Nat) (ρ σ τ : Val n) → third n ρ σ τ ≡ third n ρ τ σ
third-later zero    _       _       _       = refl
third-later (suc n) (ρ , a) (σ , b) (τ , c) = pair (third-later n ρ σ τ) (odd-later a b c)

third-same : (n : Nat) {ρ ρ′ σ σ′ τ τ′ : Val n} → ρ ≡ ρ′ → σ ≡ σ′ → τ ≡ τ′ → third n ρ σ τ ≡ third n ρ′ σ′ τ′
third-same n refl refl refl = refl

look-third : (n : Nat) (ρ σ τ : Val n) (x : Var n) → look n (third n ρ σ τ) x ≡ odd (look n ρ x) (look n σ x) (look n τ x)
look-third (suc n) (ρ , a) (σ , b) (τ , c) (inl _) = refl
look-third (suc n) (ρ , a) (σ , b) (τ , c) (inr x) = look-third n ρ σ τ x

------------------------------------------------------------------------
-- 3. Conditions, selections and blocks

Closed : {A : Set} → (A → A → A → A) → (A → Set) → Set
Closed {A} f P = (x y z : A) → P x → P y → P z → P (f x y z)

module _ (n : Nat) where

  sat-closed : (c : Atom n) → Closed (third n) (λ ρ → Sat n ρ c)
  sat-closed (x is b) ρ σ τ p q r = trans (look-third n ρ σ τ x) (trans (odd-cong p q r) (odd-same b))
  sat-closed (x ≐ y)  ρ σ τ p q r = trans (look-third n ρ σ τ x) (trans (odd-cong p q r) (sym (look-third n ρ σ τ y)))
  sat-closed (x ≢ y)  ρ σ τ p q r e = not-its-own (odd (look n ρ y) (look n σ y) (look n τ y))
    (trans (sym (odd-not (look n ρ y) (look n σ y) (look n τ y)))
    (trans (sym (odd-cong (other _ _ p) (other _ _ q) (other _ _ r)))
    (trans (sym (look-third n ρ σ τ x)) (trans e (look-third n ρ σ τ y)))))

  all-closed : (cs : Problem n) → Closed (third n) (λ ρ → All n ρ cs)
  all-closed []       ρ σ τ _        _        _        = tt
  all-closed (c ∷ cs) ρ σ τ (p , ps) (q , qs) (r , rs) = sat-closed c ρ σ τ p q r , all-closed cs ρ σ τ ps qs rs

  picked-third : (j : Nat) (s : Selection n j) (ρ σ τ : Val n) → picked n j s (third n ρ σ τ) ≡ third j (picked n j s ρ) (picked n j s σ) (picked n j s τ)
  picked-third zero    s       ρ σ τ = refl
  picked-third (suc j) (s , x) ρ σ τ = pair (picked-third j s ρ σ τ) (look-third n ρ σ τ x)

block-closed : {j : Nat} (a : Block j) → Closed (third j) (Shows a)
block-closed {j} (block w s ds) _ _ _ (ρ , p , e) (σ , q , f) (τ , r , g) =
  third w ρ σ τ , all-closed w ds ρ σ τ p q r , trans (picked-third w j s ρ σ τ) (third-same j e f g)

-- What two closed sets share is closed.
both-closed : {A : Set} (f : A → A → A → A) {P Q : A → Set} → Closed f P → Closed f Q → Closed f (λ a → P a × Q a)
both-closed f p q x y z (a , a′) (b , b′) (c , c′) = p x y z a b c , q x y z a′ b′ c′
