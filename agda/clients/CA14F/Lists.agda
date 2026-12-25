{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, places in lists: by a number, by evidence, and before and after a filter.
module CA14F.Lists where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA12D.Numbers using (Holds)
open import CA12D.Replay using (put; filter)

private variable
  A B : Set

nth : List A → Nat → Maybe A
nth []       n       = nothing
nth (x ∷ xs) zero    = just x
nth (x ∷ xs) (suc n) = nth xs n

map : (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

apply : (A → B) → Maybe A → Maybe B
apply f nothing  = nothing
apply f (just x) = just (f x)

nth-map : (f : A → B) (xs : List A) (n : Nat) → nth (map f xs) n ≡ apply f (nth xs n)
nth-map f []       n       = refl
nth-map f (x ∷ xs) zero    = refl
nth-map f (x ∷ xs) (suc n) = nth-map f xs n

-- The number of a position, and the position with a number.
index : {v : A} (xs : List A) → v ∈ xs → Nat
index (x ∷ xs) (inl _) = zero
index (x ∷ xs) (inr m) = suc (index xs m)

just-injective : {x y : A} → just x ≡ just y → x ≡ y
just-injective {x = x} e = cong (λ { nothing → x ; (just z) → z }) e

place : {v : A} (xs : List A) (n : Nat) → nth xs n ≡ just v → Σ (v ∈ xs) λ m → index xs m ≡ n
place []       n       ()
place (x ∷ xs) zero    e = inl (just-injective e) , refl
place (x ∷ xs) (suc n) e = let m , i = place xs n e in inr m , cong suc i

nth-index : {v : A} (xs : List A) (m : v ∈ xs) → nth xs (index xs m) ≡ just v
nth-index (x ∷ xs) (inl e) = cong just e
nth-index (x ∷ xs) (inr m) = nth-index xs m

------------------------------------------------------------------------
-- After a filter an entry has the number of the KEPT entries before it. That is another number in general.

one-if : Bool → Nat
one-if true  = 1
one-if false = 0

kept-before : (A → Bool) → List A → Nat → Nat
kept-before q []       n       = 0
kept-before q (x ∷ xs) zero    = 0
kept-before q (x ∷ xs) (suc n) = one-if (q x) + kept-before q xs n

after-filter : (q : A → Bool) (xs : List A) (n : Nat) {v : A} → nth xs n ≡ just v → Holds (q v)
             → nth (filter q xs) (kept-before q xs n) ≡ just v
after-filter q []       n       () h
after-filter q (x ∷ xs) zero    {v} e h = first (q x) (subst (λ w → Holds (q w)) (sym (just-injective e)) h)
  where
  first : (d : Bool) → Holds d → nth (put d x (filter q xs)) 0 ≡ just v
  first true  _ = e
  first false ()
after-filter q (x ∷ xs) (suc n) {v} e h = later (q x)
  where
  later : (d : Bool) → nth (put d x (filter q xs)) (one-if d + kept-before q xs n) ≡ just v
  later true  = after-filter q xs n e h
  later false = after-filter q xs n e h
