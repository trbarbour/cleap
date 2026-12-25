{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H, about lists: when the lists joined by `each` have no member twice, and how
-- long the result is.
module CA18H.Lists where

open import Agda.Builtin.Nat public using (_*_)
open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; unique; _≅_; to; from; from-to; ∈-each; each; keep; sym; trans; cong)
open import CA15C.Finite using (Once; size)

private variable
  A B : Set

-- All of a type, each once.
record Every (A : Set) : Set where
  field
    list : List A
    all  : (a : A) → a ∈ list
    once : Once list
open Every public

total : (A → Nat) → List A → Nat
total f []       = zero
total f (x ∷ xs) = f x + total f xs

size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
size-++ []       ys = refl
size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

size-each : (xs : List A) (f : A → List B) → size (each xs f) ≡ total (λ x → size (f x)) xs
size-each []       f = refl
size-each (x ∷ xs) f = trans (size-++ (f x) (each xs f)) (cong (size (f x) +_) (size-each xs f))

total-same : (f g : A → Nat) (xs : List A) → ((x : A) → x ∈ xs → f x ≡ g x) → total f xs ≡ total g xs
total-same f g []       h = refl
total-same f g (x ∷ xs) h = trans (cong (_+ total f xs) (h x (inl refl))) (cong (g x +_) (total-same f g xs λ y m → h y (inr m)))

total-const : (k : Nat) (xs : List A) → total (λ _ → k) xs ≡ size xs * k
total-const k []       = refl
total-const k (_ ∷ xs) = cong (k +_) (total-const k xs)

-- If a member of `f x` tells which `x` it came from, nothing is listed twice.
each-once : (xs : List A) (f : A → List B) (origin : B → A) → ((x : A) (b : B) → b ∈ f x → origin b ≡ x)
          → Once xs → ((x : A) → Once (f x)) → Once (each xs f)
each-once xs f origin came o k b p q =
  trans (sym (from-to (∈-each xs f) p)) (trans (cong (from (∈-each xs f)) (same (to (∈-each xs f) p) (to (∈-each xs f) q))) (from-to (∈-each xs f) q))
  where
  same : (s t : Σ _ λ x → (x ∈ xs) × (b ∈ f x)) → s ≡ t
  same (x , i , m) (y , j , n) = at y (trans (sym (came x b m)) (came y b n)) j n
    where
    at : (y : _) → x ≡ y → (j : y ∈ xs) (n : b ∈ f y) → (x , i , m) ≡ (y , j , n)
    at _ refl j n = trans (cong (λ i → x , i , m) (o x i j)) (cong (λ m → x , j , m) (k x b m n))

one-once : Discrete A → (a : A) → Once (a ∷ [])
one-once same a b (inl p) (inl q) = cong inl (unique same p q)
one-once same a b (inl _) (inr ())
one-once same a b (inr ()) _

keep-once : {P : Set} → Discrete A → (d : Dec P) (a : A) → Once (keep d a)
keep-once same (yes _) a = one-once same a
keep-once same (no _)  a = λ _ ()

keep-out : {P : Set} (d : Dec P) {a b : A} → b ∈ keep d a → P × (a ≡ b)
keep-out (yes p) (inl e) = p , e

keep-in : {P : Set} (d : Dec P) {a b : A} → P → a ≡ b → b ∈ keep d a
keep-in (yes _) _ e = inl e
keep-in (no k)  p _ = ⊥-elim (k p)
