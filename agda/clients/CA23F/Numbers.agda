{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, the few facts about numbers and lists that the proofs need.
module CA23F.Numbers where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA14C.Program using (map)
open import CA14C.Project using (size)

private variable
  A B : Set

plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
plus refl refl = refl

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

*-plus : (a b w : Nat) → (a + b) * w ≡ a * w + b * w
*-plus zero    b w = refl
*-plus (suc a) b w = trans (cong (w +_) (*-plus a b w)) (sym (+-assoc w (a * w) (b * w)))

≤-refl : (a : Nat) → a ≤ a
≤-refl zero    = tt
≤-refl (suc a) = ≤-refl a

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q
≤-trans (suc a) zero    c       () q
≤-trans (suc a) (suc b) zero    p ()

≤-more : (a b : Nat) → a ≤ a + b
≤-more zero    b = tt
≤-more (suc a) b = ≤-more a b

≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
≤-plus zero    zero    c d p q = q
≤-plus zero    (suc b) c d p q = ≤-trans c (b + d) (suc (b + d)) (≤-plus zero b c d tt q) (up (b + d))
  where
  up : (a : Nat) → a ≤ suc a
  up zero    = tt
  up (suc a) = up a
≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

≤-same : {a b : Nat} → a ≡ b → a ≤ b
≤-same {a} refl = ≤-refl a

size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
size-map g []       = refl
size-map g (_ ∷ xs) = cong suc (size-map g xs)

size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
size-++ []       ys = refl
size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)
