{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C, about lists: two lists that have the same members once each are equally
-- long. So a number of members needs no particular list.
module CA15C.Finite where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; unique; sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val)

private variable
  A B : Set

Once : List A → Set
Once {A} xs = (a : A) (p q : a ∈ xs) → p ≡ q

size : List A → Nat
size []       = zero
size (_ ∷ xs) = suc (size xs)

inl≢inr : {p : A} {q : B} → inl p ≡ inr q → ⊥
inl≢inr e = subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt

inr-same : {p q : B} → _≡_ {A = A ⊎ B} (inr p) (inr q) → p ≡ q
inr-same {p = p} e = cong (λ { (inl _) → p ; (inr r) → r }) e

private
  without : {a : A} (ys : List A) → a ∈ ys → List A
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr m) = y ∷ without ys m

  without-size : {a : A} (ys : List A) (m : a ∈ ys) → size ys ≡ suc (size (without ys m))
  without-size (y ∷ ys) (inl _) = refl
  without-size (y ∷ ys) (inr m) = cong suc (without-size ys m)

  still : {a b : A} (ys : List A) (m : a ∈ ys) → b ∈ ys → (b ≡ a → ⊥) → b ∈ without ys m
  still (y ∷ ys) (inl e) (inl f) n = ⊥-elim (n (trans (sym f) e))
  still (y ∷ ys) (inl e) (inr k) n = k
  still (y ∷ ys) (inr m) (inl f) n = inl f
  still (y ∷ ys) (inr m) (inr k) n = inr (still ys m k n)

  size-≤ : (xs ys : List A) → Once xs → ((a : A) → a ∈ xs → a ∈ ys) → size xs ≤ size ys
  size-≤ []       ys o f = tt
  size-≤ (x ∷ xs) ys o f = subst (suc (size xs) ≤_) (sym (without-size ys m))
    (size-≤ xs (without ys m) (λ a p q → inr-same (o a (inr p) (inr q))) λ a k → still ys m (f a (inr k)) λ e → inl≢inr (o a (inl (sym e)) (inr k)))
    where m = f x (inl refl)

  antisym : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  antisym zero    zero    p q = refl
  antisym (suc m) (suc n) p q = cong suc (antisym m n p q)

size-same : (xs ys : List A) → Once xs → Once ys → ((a : A) → a ∈ xs → a ∈ ys) → ((a : A) → a ∈ ys → a ∈ xs) → size xs ≡ size ys
size-same xs ys o p f g = antisym (size xs) (size ys) (size-≤ xs ys o f) (size-≤ ys xs p g)

------------------------------------------------------------------------
-- Valuations can be compared, so an equation between two has one proof.

val-discrete : (n : Nat) → Discrete (Val n)
val-discrete zero    _       _       = yes refl
val-discrete (suc n) (ρ , a) (ω , b) = both (val-discrete n ρ ω) (bit a b)
  where
  bit : (a b : Bool) → Dec (a ≡ b)
  bit true  true  = yes refl
  bit false false = yes refl
  bit true  false = no λ ()
  bit false true  = no λ ()
  pair : ρ ≡ ω → a ≡ b → (ρ , a) ≡ (ω , b)
  pair refl refl = refl
  both : Dec (ρ ≡ ω) → Dec (a ≡ b) → Dec ((ρ , a) ≡ (ω , b))
  both (yes p) (yes q) = yes (pair p q)
  both (yes p) (no k)  = no λ e → k (cong snd′ e)
    where
    snd′ : Val (suc n) → Bool
    snd′ (_ , c) = c
  both (no k)  _       = no λ e → k (cong fst′ e)
    where
    fst′ : Val (suc n) → Val n
    fst′ (r , _) = r

one-proof : (n : Nat) {ρ ω : Val n} (p q : ρ ≡ ω) → p ≡ q
one-proof n = unique (val-discrete n)
