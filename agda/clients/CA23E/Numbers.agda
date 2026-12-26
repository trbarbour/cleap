{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, the few facts about numbers and sizes that the proofs need.
module CA23E.Numbers where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import CA14C.Program using (map)
open import CA14C.Project using (size)

private variable
  A B : Set

plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
plus refl refl = refl

+-zero : (a : Nat) → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- Not below: the rest is exact.
over : (b k : Nat) → (k < b) ≡ false → b + (k - b) ≡ k
over zero    k       e = refl
over (suc b) (suc k) e = cong suc (over b k e)

below-add : (a b k : Nat) → ((a + k) < (a + b)) ≡ (k < b)
below-add zero    b k = refl
below-add (suc a) b k = below-add a b k

not-below : (a k : Nat) → ((a + k) < a) ≡ false
not-below zero    zero    = refl
not-below zero    (suc k) = refl
not-below (suc a) k       = not-below a k

minus : (a k : Nat) → (a + k) - a ≡ k
minus zero    zero    = refl
minus zero    (suc k) = refl
minus (suc a) k       = minus a k

below-more : (k a b : Nat) → (k < a) ≡ true → (k < (a + b)) ≡ true
below-more zero    (suc a) b e = refl
below-more (suc k) (suc a) b e = below-more k a b e

or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
or-else true  = inl refl
or-else false = inr refl

size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
size-map g []       = refl
size-map g (_ ∷ xs) = cong suc (size-map g xs)

size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
size-++ []       ys = refl
size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : (a b : Nat) → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

-- The two in the middle change places.
middle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
middle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))
