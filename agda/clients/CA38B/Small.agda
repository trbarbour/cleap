{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B, small bounds, for every condition and not only for what a request can say. With x up to 1 one guard is enough, so a second one adds
-- nothing. With x up to 2 two guards are always enough. Agda goes through all truth tables.
module CA38B.Small where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA35B.Language
open import CA36A.Wider using (Single; decide; sound)
open import CA37B.Choose using (Beyond; Alike; beyond-alike)
open import CA38B.Choose
open import CA38B.Rows using (both-guard)

------------------------------------------------------------------------
-- 1. All truth tables

every : (Bool → Bool) → Bool
every f = f true && f false

every-right : (f : Bool → Bool) → every f ≡ true → (a : Bool) → f a ≡ true
every-right f e true  = left-true (f true) (f false) e
  where
  left-true : (a c : Bool) → (a && c) ≡ true → a ≡ true
  left-true true  c e = refl
  left-true false c ()
every-right f e false = right-true (f true) (f false) e
  where
  right-true : (a c : Bool) → (a && c) ≡ true → c ≡ true
  right-true true  c e = e
  right-true false c ()

-- The condition with these values at (0 , 0), (1 , 0), (1 , 1), (2 , 0), (2 , 1), (2 , 2)
values : (a c d e f g : Bool) → Condition
values a c d e f g 0 y = a
values a c d e f g 1 0 = c
values a c d e f g 1 _ = d
values a c d e f g _ 0 = e
values a c d e f g _ 1 = f
values a c d e f g _ _ = g

its-values : Condition → Condition
its-values H = values (H 0 0) (H 1 0) (H 1 1) (H 2 0) (H 2 1) (H 2 2)

same-values : (H : Condition) → Alike 2 H (its-values H)
same-values H 0 0 _ _ = refl
same-values H 1 0 _ _ = refl
same-values H 1 1 _ _ = refl
same-values H 2 0 _ _ = refl
same-values H 2 1 _ _ = refl
same-values H 2 2 _ _ = refl
same-values H 0 (suc y) _ ()
same-values H 1 (suc (suc y)) _ ()
same-values H 2 (suc (suc (suc y))) _ ()
same-values H (suc (suc (suc x))) y () _

------------------------------------------------------------------------
-- 2. How many guards does a condition need?

data Need : Set where
  no-guard one-guard two-guards more : Need

need-of : {H : Condition} {b : Nat} → Named H b ⊎ Single H b ⊎ Beyond H b → Double H b ⊎ None H b → Need
need-of (inl _)       _       = no-guard
need-of (inr (inl _)) _       = one-guard
need-of (inr (inr _)) (inl _) = two-guards
need-of (inr (inr _)) (inr _) = more

need : Condition → Nat → Need
need H b = need-of (decide H b) (find-two H b)

within-one within-two : Need → Bool
within-one no-guard   = true
within-one one-guard  = true
within-one two-guards = false
within-one more       = false
within-two no-guard   = true
within-two one-guard  = true
within-two two-guards = true
within-two more       = false

beyond-one : (H : Condition) (b : Nat) → within-one (need H b) ≡ true → Beyond H b → ⊥
beyond-one H b = by (decide H b) (find-two H b)
  where
  by : (q : Named H b ⊎ Single H b ⊎ Beyond H b) (f : Double H b ⊎ None H b) → within-one (need-of q f) ≡ true → Beyond H b → ⊥
  by (inl n)       f       e k = fst k _ _ (exact n)
  by (inr (inl g)) f       e k = snd k _ _ (sound H b g)
  by (inr (inr _)) (inl _) () k
  by (inr (inr _)) (inr _) () k

beyond-two : (H : Condition) (b : Nat) → within-two (need H b) ≡ true → Beyond-two H b → ⊥
beyond-two H b = by (decide H b) (find-two H b)
  where
  by : (q : Named H b ⊎ Single H b ⊎ Beyond H b) (f : Double H b ⊎ None H b) → within-two (need-of q f) ≡ true → Beyond-two H b → ⊥
  by (inl n)       f       e k = fst (fst k) _ _ (exact n)
  by (inr (inl g)) f       e k = snd (fst k) _ _ (sound H b g)
  by (inr (inr _)) (inl g) e k = snd k _ _ _ _ (both-guard H b g)
  by (inr (inr _)) (inr _) () k

------------------------------------------------------------------------
-- 3. The two bounds

-- With x up to 1 the values from (2 , 0) on don't matter.
at-1 : (a c d : Bool) → Bool
at-1 a c d = within-one (need (values a c d false false false) 1)

at-2 : (a c d e f g : Bool) → Bool
at-2 a c d e f g = within-two (need (values a c d e f g) 2)

all-at-1 : every (λ a → every λ c → every λ d → at-1 a c d) ≡ true
all-at-1 = refl

all-at-2 : every (λ a → every λ c → every λ d → every λ e → every λ f → every λ g → at-2 a c d e f g) ≡ true
all-at-2 = refl

each-at-1 : (a c d : Bool) → at-1 a c d ≡ true
each-at-1 a c d = every-right (λ d → at-1 a c d) (every-right (λ c → every λ d → at-1 a c d) (every-right (λ a → every λ c → every λ d → at-1 a c d) all-at-1 a) c) d

each-at-2 : (a c d e f g : Bool) → at-2 a c d e f g ≡ true
each-at-2 a c d e f g =
  every-right (λ g → at-2 a c d e f g) (
  every-right (λ f → every λ g → at-2 a c d e f g) (
  every-right (λ e → every λ f → every λ g → at-2 a c d e f g) (
  every-right (λ d → every λ e → every λ f → every λ g → at-2 a c d e f g) (
  every-right (λ c → every λ d → every λ e → every λ f → every λ g → at-2 a c d e f g) (
  every-right (λ a → every λ c → every λ d → every λ e → every λ f → every λ g → at-2 a c d e f g) all-at-2 a) c) d) e) f) g

one-is-enough : (H : Condition) → Beyond H 1 → ⊥
one-is-enough H k = beyond-one K 1 (each-at-1 (H 0 0) (H 1 0) (H 1 1)) (beyond-alike 1 H K alike k)
  where
  K = values (H 0 0) (H 1 0) (H 1 1) false false false
  alike : Alike 1 H K
  alike 0 0 _ _ = refl
  alike 1 0 _ _ = refl
  alike 1 1 _ _ = refl
  alike 0 (suc y) _ ()
  alike 1 (suc (suc y)) _ ()
  alike (suc (suc x)) y () _

two-are-enough : (H : Condition) → Beyond-two H 2 → ⊥
two-are-enough H k = beyond-two (its-values H) 2
  (each-at-2 (H 0 0) (H 1 0) (H 1 1) (H 2 0) (H 2 1) (H 2 2))
  (beyond-two-alike 2 H (its-values H) (same-values H) k)
