{-# OPTIONS --safe --cubical-compatible #-}

-- Equations between polynomials in one number, decided by their coefficients. Only
-- the closed formulae of CA10C.Formula need it.
module CA10C.Polynomials where

open import Kics.Base
open import Kics.Bag
open import Agda.Builtin.Nat using (_*_)

+-zero : (a : Nat) → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : (a b : Nat) → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-swap : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-swap a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d))
  (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

*-distribˡ : (a b c : Nat) → a * (b + c) ≡ a * b + a * c
*-distribˡ zero    b c = refl
*-distribˡ (suc a) b c = trans (cong ((b + c) +_) (*-distribˡ a b c)) (+-swap b c (a * b) (a * c))

*-distribʳ : (a b c : Nat) → (a + b) * c ≡ a * c + b * c
*-distribʳ zero    b c = refl
*-distribʳ (suc a) b c = trans (cong (c +_) (*-distribʳ a b c)) (sym (+-assoc c (a * c) (b * c)))

*-assoc : (a b c : Nat) → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c = trans (*-distribʳ b (a * b) c) (cong ((b * c) +_) (*-assoc a b c))

*-zero : (a : Nat) → a * 0 ≡ 0
*-zero zero    = refl
*-zero (suc a) = *-zero a

*-suc : (a b : Nat) → a * suc b ≡ a + a * b
*-suc zero    b = refl
*-suc (suc a) b = cong suc (trans (cong (b +_) (*-suc a b))
  (trans (sym (+-assoc b a (a * b))) (trans (cong (_+ (a * b)) (+-comm b a)) (+-assoc a b (a * b)))))

*-comm : (a b : Nat) → a * b ≡ b * a
*-comm zero    b = sym (*-zero b)
*-comm (suc a) b = trans (cong (b +_) (*-comm a b)) (sym (*-suc b a))

infixl 6 _⊞_
infixl 7 _⊠_
data Poly : Set where
  k       : Poly
  #_      : Nat → Poly
  _⊞_ _⊠_ : Poly → Poly → Poly

infix 8 #_

⟦_⟧ : Poly → Nat → Nat
⟦ k ⟧     x = x
⟦ # c ⟧   x = c
⟦ p ⊞ q ⟧ x = ⟦ p ⟧ x + ⟦ q ⟧ x
⟦ p ⊠ q ⟧ x = ⟦ p ⟧ x * ⟦ q ⟧ x

-- Coefficients, that of the lowest power first.
at : List Nat → Nat → Nat
at []       x = 0
at (c ∷ cs) x = c + x * at cs x

add : List Nat → List Nat → List Nat
add []       ds       = ds
add (c ∷ cs) []       = c ∷ cs
add (c ∷ cs) (d ∷ ds) = c + d ∷ add cs ds

scale : Nat → List Nat → List Nat
scale a []       = []
scale a (c ∷ cs) = a * c ∷ scale a cs

times : List Nat → List Nat → List Nat
times []       ds = []
times (c ∷ cs) ds = add (scale c ds) (0 ∷ times cs ds)

normal : Poly → List Nat
normal k       = 0 ∷ 1 ∷ []
normal (# c)   = c ∷ []
normal (p ⊞ q) = add (normal p) (normal q)
normal (p ⊠ q) = times (normal p) (normal q)

add-at : (cs ds : List Nat) (x : Nat) → at (add cs ds) x ≡ at cs x + at ds x
add-at []       ds       x = refl
add-at (c ∷ cs) []       x = sym (+-zero _)
add-at (c ∷ cs) (d ∷ ds) x = trans (cong (λ r → (c + d) + x * r) (add-at cs ds x))
  (trans (cong ((c + d) +_) (*-distribˡ x (at cs x) (at ds x))) (+-swap c d (x * at cs x) (x * at ds x)))

scale-at : (a : Nat) (cs : List Nat) (x : Nat) → at (scale a cs) x ≡ a * at cs x
scale-at a []       x = sym (*-zero a)
scale-at a (c ∷ cs) x = trans (cong (λ r → a * c + x * r) (scale-at a cs x))
  (trans (cong ((a * c) +_) (trans (sym (*-assoc x a (at cs x))) (trans (cong (_* at cs x) (*-comm x a)) (*-assoc a x (at cs x)))))
    (sym (*-distribˡ a c (x * at cs x))))

times-at : (cs ds : List Nat) (x : Nat) → at (times cs ds) x ≡ at cs x * at ds x
times-at []       ds x = refl
times-at (c ∷ cs) ds x = trans (add-at (scale c ds) (0 ∷ times cs ds) x)
  (trans (cong (_+ (x * at (times cs ds) x)) (scale-at c ds x))
  (trans (cong ((c * at ds x) +_) (trans (cong (x *_) (times-at cs ds x)) (sym (*-assoc x (at cs x) (at ds x)))))
    (sym (*-distribʳ c (x * at cs x) (at ds x)))))

normal-at : (p : Poly) (x : Nat) → at (normal p) x ≡ ⟦ p ⟧ x
normal-at k       x = trans (cong (x *_) (trans (cong suc (*-zero x)) refl)) (trans (*-suc x 0) (trans (cong (x +_) (*-zero x)) (+-zero x)))
normal-at (# c)   x = trans (cong (c +_) (*-zero x)) (+-zero c)
normal-at (p ⊞ q) x = trans (add-at (normal p) (normal q) x) (trans (cong (_+ at (normal q) x) (normal-at p x)) (cong (⟦ p ⟧ x +_) (normal-at q x)))
normal-at (p ⊠ q) x = trans (times-at (normal p) (normal q) x) (trans (cong (_* at (normal q) x) (normal-at p x)) (cong (⟦ p ⟧ x *_) (normal-at q x)))

same-polynomial : (p q : Poly) → normal p ≡ normal q → (x : Nat) → ⟦ p ⟧ x ≡ ⟦ q ⟧ x
same-polynomial p q e x = trans (sym (normal-at p x)) (trans (cong (λ cs → at cs x) e) (normal-at q x))
