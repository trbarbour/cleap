{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F: the page that is computed at its place is the slice of CA23M's list, and so
-- of the generated search, for every offset, length, target, bounds and fuel. The count is
-- the length of the list.
module CA24F.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc; answers; status)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA21O.Source using () renaming (result to outcome-of)
open import CA23M.Direct
open import CA23M.Client using (drop; take; page; reply; by-arithmetic)
open import CA23M.Right using (payments-right; direct-right)
open import CA24F.Jump

private
  -- The start and the list behind it
  listed : (b : Nat) → Start → List (Nat × Nat)
  listed b nothing        = []
  listed b (just (y , x)) = going b y x

  start-list : (b c m y x : Nat) → from-paid b c m y x ≡ listed b (search-start b c m y x)
  start-list b c m y x = by (paid-for b c m y x) y x
    where
    by : (d : Bool) (y x : Nat) → tries b c m d y x ≡ listed b (try-start b c m d y x)
    by true  y       x = refl
    by false zero    x = refl
    by false (suc y) x = by (paid-for b c m y (suc (suc x))) y (suc (suc x))

list-from-start : (t b c m : Nat) → payments t b c m ≡ listed b (start t b c m)
list-from-start zero    b c m = refl
list-from-start (suc r) b c m = start-list b c m (most r b c m) (r - most r b c m * 2)

------------------------------------------------------------------------
-- Leaving out the first i

private
  too-many : (b y x : Nat) → suc b ≤ x → going b y x ≡ []
  too-many b y x l = cong (λ d → goes b d y x) (test-false x b l)

  drop-[] : {A : Set} (i : Nat) → drop {A} i [] ≡ []
  drop-[] zero    = refl
  drop-[] (suc i) = refl

  -- 2 more, i times
  onwards : (x i : Nat) → suc (suc x) + i * 2 ≡ x + suc i * 2
  onwards x i = arrange (1 ∷ x ∷ i * 2 ∷ []) (# 0 ⊕ (# 0 ⊕ # 1) ⊕ # 2) (# 1 ⊕ (# 0 ⊕ (# 0 ⊕ # 2))) refl

dropped : (b i y x : Nat) → i ≤ y → drop i (going b y x) ≡ going b (y - i) (x + i * 2)
dropped b zero    y       x l = cong (going b y) (sym (+-zero x))
dropped b (suc i) (suc y) x l = by (x ≤ᵇ b) (tested x b)
  where
  by : (d : Bool) → Means x b d → drop (suc i) (goes b d (suc y) x) ≡ going b (y - i) (x + suc i * 2)
  by true  _ = trans (dropped b i y (suc (suc x)) l) (cong (going b (y - i)) (onwards x i))
  by false k = sym (too-many b (y - i) (x + suc i * 2) (≤-trans (suc b) x (x + suc i * 2) k (subst (x ≤_) (+-comm (suc i * 2) x) (more (suc i * 2) x))))

dropped-all : (b i y x : Nat) → suc y ≤ i → drop i (going b y x) ≡ []
dropped-all b (suc i) y x l = by (x ≤ᵇ b) y l
  where
  by : (d : Bool) (y : Nat) → y ≤ i → drop (suc i) (goes b d y x) ≡ []
  by false y       l = refl
  by true  zero    l = drop-[] i
  by true  (suc y) l = dropped-all b i y (suc (suc x)) l

private
  take-[] : (n : Nat) → take {Nat × Nat} n [] ≡ []
  take-[] zero    = refl
  take-[] (suc n) = refl

  jump-right : (b n i y x : Nat) → jump-from b n i y x ≡ page i n (going b y x)
  jump-right b n i y x = by (i ≤ᵇ y) (tested i y)
    where
    by : (d : Bool) → Means i y d → choose d (take n (going b (y - i) (x + i * 2))) [] ≡ page i n (going b y x)
    by true  l = cong (take n) (sym (dropped b i y x l))
    by false l = sym (trans (cong (take n) (dropped-all b i y x l)) (take-[] n))

  page-of-start : (b i n : Nat) (s : Start) → from-start b i n s ≡ page i n (listed b s)
  page-of-start b i zero    nothing        = refl
  page-of-start b i (suc n) nothing        = sym (cong (take (suc n)) (drop-[] {Nat × Nat} i))
  page-of-start b i n       (just (y , x)) = jump-right b n i y x

-- The whole reply, with the status, also for a page without a payment
jumped-right : (i n t b c m : Nat) → jumped i n t b c m ≡ by-arithmetic i n t b c m
jumped-right i n t b c m = cong (λ vs → reply vs _) (trans (page-of-start b i n (start t b c m)) (cong (page i n) (sym (list-from-start t b c m))))

-- The same of the generated search
jumped-search : (i n t b c m : Nat) → jumped i n t b c m ≡ reply (page i n (answers (outcome-of t b c m))) (status (outcome-of t b c m))
jumped-search i n t b c m = trans (jumped-right i n t b c m) (cong (λ o → reply (page i n (answers o)) (status o)) (direct-right t b c m))

------------------------------------------------------------------------
-- The count

size : {A : Set} → List A → Nat
size []       = 0
size (v ∷ vs) = suc (size vs)

private
  only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  only-one zero    zero    p q = refl
  only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

  -- A minimum is known by what is below it.
  minimum : (m n k : Nat) → k ≤ m → k ≤ n → ((z : Nat) → z ≤ m → z ≤ n → z ≤ k) → smaller m n ≡ k
  minimum m n k p q h = by (smaller-fits m n (smaller m n) (≤-refl (smaller m n)))
    where
    by : (smaller m n ≤ m) × (smaller m n ≤ n) → smaller m n ≡ k
    by (a , b) = only-one (smaller m n) k (h (smaller m n) a b) (smaller-greatest m n k p q)

  half-step : (n : Nat) → quotient (suc (suc n)) 1 ≡ suc (quotient n 1)
  half-step n = only-one (quotient (suc (suc n)) 1) (suc (quotient n 1)) (up (quotient (suc (suc n)) 1) (quotient-fits (suc (suc n)) 1 (quotient (suc (suc n)) 1) (≤-refl (quotient (suc (suc n)) 1))))
    (quotient-greatest (suc (suc n)) 1 (suc (quotient n 1)) (quotient-fits n 1 (quotient n 1) (≤-refl (quotient n 1))))
    where
    up : (q : Nat) → q * 2 ≤ suc (suc n) → q ≤ suc (quotient n 1)
    up zero    l = tt
    up (suc q) l = quotient-greatest n 1 q l

  half-end : (n : Nat) → n ≤ 1 → quotient n 1 ≡ 0
  half-end zero       l = refl
  half-end (suc zero) l = refl

  smaller-suc : (m n : Nat) → smaller (suc m) (suc n) ≡ suc (smaller m n)
  smaller-suc m n = minimum (suc m) (suc n) (suc (smaller m n)) (fst (low (≤-refl (smaller m n)))) (snd (low (≤-refl (smaller m n)))) below
    where
    low : smaller m n ≤ smaller m n → (smaller m n ≤ m) × (smaller m n ≤ n)
    low = smaller-fits m n (smaller m n)
    below : (z : Nat) → z ≤ suc m → z ≤ suc n → z ≤ suc (smaller m n)
    below zero    p q = tt
    below (suc z) p q = smaller-greatest m n z p q

  counted : (b y x : Nat) → x ≤ b → smaller (suc y) (suc (quotient (b - x) 1)) ≡ size (goes b true y x)
  counted b zero    x l = minimum 1 (suc (quotient (b - x) 1)) 1 tt tt (λ z p q → p)
  counted b (suc y) x l = trans (smaller-suc (suc y) (quotient (b - x) 1)) (cong suc (next (suc (suc x) ≤ᵇ b) (tested (suc (suc x)) b)))
    where
    -- What is left of the ones after two more
    left : (b x : Nat) → suc (suc x) ≤ b → b - x ≡ suc (suc (b - suc (suc x)))
    left (suc (suc b)) zero    l = refl
    left (suc b)       (suc x) l = left b x l
    short : (b x : Nat) → b ≤ suc x → b - x ≤ 1
    short b x l = difference-least b x 1 (subst (b ≤_) (+-comm 1 x) l)
    next : (d : Bool) → Means (suc (suc x)) b d → smaller (suc y) (quotient (b - x) 1) ≡ size (goes b d y (suc (suc x)))
    next true  k = trans (cong (smaller (suc y)) (trans (cong (λ n → quotient n 1) (left b x k)) (half-step (b - suc (suc x))))) (counted b y (suc (suc x)) k)
    next false k = trans (cong (smaller (suc y)) (half-end (b - x) (short b x k))) (minimum (suc y) 0 0 tt tt (λ z p q → q))

  count-right : (b y x : Nat) → count-from b y x ≡ size (going b y x)
  count-right b y x = by (x ≤ᵇ b) (tested x b)
    where
    by : (d : Bool) → Means x b d → choose d (smaller (suc y) (suc (quotient (b - x) 1))) 0 ≡ size (goes b d y x)
    by true  l = counted b y x l
    by false l = refl

how-many-right : (t b c m : Nat) → how-many t b c m ≡ size (payments t b c m)
how-many-right t b c m = trans (by (start t b c m)) (cong size (sym (list-from-start t b c m)))
  where
  by : (s : Start) → at-start s 0 (count-from b) ≡ size (listed b s)
  by nothing        = refl
  by (just (y , x)) = count-right b y x

------------------------------------------------------------------------
-- One pair, without a list

first : {A : Set} → List A → Maybe A
first []       = nothing
first (v ∷ vs) = just v

private
  past : {A : Set} (k : Nat) (vs : List A) → size vs ≤ k → first (drop k vs) ≡ nothing
  past k       []       l = cong first (drop-[] k)
  past (suc k) (v ∷ vs) l = past k vs l

  inside : (b k y x : Nat) → suc k ≤ size (going b y x) → first (drop k (going b y x)) ≡ just (x + k * 2 , y - k)
  inside b k y x = by (x ≤ᵇ b) k y x
    where
    by : (d : Bool) (k y x : Nat) → suc k ≤ size (goes b d y x) → first (drop k (goes b d y x)) ≡ just (x + k * 2 , y - k)
    by true zero    zero    x l = cong (λ n → just (n , 0)) (sym (+-zero x))
    by true zero    (suc y) x l = cong (λ n → just (n , suc y)) (sym (+-zero x))
    by true (suc k) (suc y) x l = trans (by (suc (suc x) ≤ᵇ b) k y (suc (suc x)) l) (cong (λ n → just (n , y - k)) (onwards x k))

private
  pair-in : (b k y x : Nat) → pair-from b k y x ≡ first (drop k (going b y x))
  pair-in b k y x = by (suc k ≤ᵇ count-from b y x) (tested (suc k) (count-from b y x))
    where
    n = count-from b y x
    by : (d : Bool) → Means (suc k) n d → choose d (just (x + k * 2 , y - k)) nothing ≡ first (drop k (going b y x))
    by true  l = sym (inside b k y x (subst (suc k ≤_) (count-right b y x) l))
    by false l = sym (past k (going b y x) (subst (_≤ k) (count-right b y x) l))

-- The k-th payment is given by a formula, and there is none from the count on.
pair-right : (k t b c m : Nat) → pair-at k t b c m ≡ first (drop k (payments t b c m))
pair-right k t b c m = trans (by (start t b c m)) (cong (λ vs → first (drop k vs)) (sym (list-from-start t b c m)))
  where
  by : (s : Start) → at-start s nothing (pair-from b k) ≡ first (drop k (listed b s))
  by nothing        = sym (cong first (drop-[] k))
  by (just (y , x)) = pair-in b k y x
