{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28G, the theorems. The two powers agree for every exponent, so CA24K's theorems hold
-- for the new number as they stand.
module CA28G.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val ; Problem ; _⇔_)
open import CA15B.Count using (twice^)
open import CA15B.Link using (Keys ; Distinct)
open import CA15C.Finite using (size)
open import CA19D.Spec using (Search)
open import CA21J.Exact using (now)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (power ; free-classes ; of-all ; most-tuples)
open import CA24K.Exact using (Attainable ; at-most ; complete)
open import CA28G.Before
open import CA28G.Once

same-power : (c : Nat) → power-of c ≡ twice^ c
same-power zero    = refl
same-power (suc c) = cong (λ n → n + n) (same-power c)

same-answer : (c : Maybe Nat) → power-or-none c ≡ power c
same-answer nothing  = refl
same-answer (just c) = same-power c

same-number : (n k j : Nat) (s : Selection (k + n) j) (cs : Problem k) → most-tuples-once n k j s cs ≡ most-tuples n k j s cs
same-number n k j s cs = same-answer (free-classes (k + n) j s (of-all n k cs))

-- And as they were before
same-before : (c : Nat) → two-calls^ c ≡ twice^ c
same-before zero    = refl
same-before (suc c) = cong (λ n → n + n) (same-before c)

same-number-before : (n k j : Nat) (s : Selection (k + n) j) (cs : Problem k) → most-tuples-before n k j s cs ≡ most-tuples n k j s cs
same-number-before n k j s cs = go (free-classes (k + n) j s (of-all n k cs))
  where
  go : (c : Maybe Nat) → two-calls-or-none c ≡ power c
  go nothing  = refl
  go (just c) = same-before c

------------------------------------------------------------------------
-- CA24K's two theorems about every search

module _ (n k j : Nat) (key : Keys n) (d : Distinct n key) (s : Selection (k + n) j) (cs : Problem k) (t : Search n k) (f : Nat) where

  at-most-once : size (now n k j key d s cs t f) ≤ most-tuples-once n k j s cs
  at-most-once = subst (size (now n k j key d s cs t f) ≤_) (sym (same-number n k j s cs)) (at-most n k j key d s cs t f)

  complete-once : size (now n k j key d s cs t f) ≡ most-tuples-once n k j s cs → (v : Val j) → v ∈ now n k j key d s cs t f ⇔ Attainable (k + n) j s (of-all n k cs) v
  complete-once e = complete n k j key d s cs t f (trans e (same-number n k j s cs))

------------------------------------------------------------------------
-- The additions: one for each unit of the exponent, against one less than the number itself

once-each : (c : Nat) → additions-power-of c ≡ c
once-each zero    = refl
once-each (suc c) = cong suc (once-each c)

as-many-as-the-number : (c : Nat) → suc (additions-two-calls c) ≡ two-calls^ c
as-many-as-the-number zero    = refl
as-many-as-the-number (suc c) = trans (cong suc (sym (later a a))) (cong (λ n → n + n) (as-many-as-the-number c))
  where
  a = additions-two-calls c
  later : (m n : Nat) → m + suc n ≡ suc (m + n)
  later zero    n = refl
  later (suc m) n = cong suc (later m n)
