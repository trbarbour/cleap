{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C: the calls of `Balanced` give the outcomes of the program with the variable charge,
-- for every charge, budget and fuel, and after any decisions. The proof is for ANY way to put
-- the uses of y together (`any-shape`), and counts them only.
module CA34C.Equal where

open import Agda.Builtin.Nat using (_<_; div-helper)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Kics.Examples using (_+ᴸ_; upToᴸ)
open import Kics.Types using (Natᴸ; pairᴸ; observePair)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (here)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minusᴸ; settledᴸ)
open import CA18B.Syntax using (Sum; at; _⊕_) renaming (run to run-sum)
open import CA19F.Certified
open import CA19F.Queries using (_×ⁿ_)
open import CA31A.Charge using (ask-charged)
open import CA31A.Stock using (Three; start; numbers; drawn)
open import CA32B.Charges using (times-1)
open import CA32B.Dispatch
open import CA32B.Prices
open import CA33C.Right using (times-suc) renaming (own-right to right-growing; own-after-right to right-growing-after)
open import CA33C.Written using (Five; by; ask-own; ask-own-after)
open import CA34C.Balanced

------------------------------------------------------------------------
-- 1. Ways to put uses of y together, and what they are worth

data Shape : Set where
  use  : Shape
  plus : Shape → Shape → Shape

sum-of : Shape → Sum Five
sum-of use        = at here
sum-of (plus g h) = sum-of g ⊕ sum-of h

uses-of : Shape → Nat
uses-of use        = 1
uses-of (plus g h) = uses-of g + uses-of h

price-of : Supply → Shape → Price
price-of s use        = the-draw
price-of s (plus g h) = add (left s) (price-of (left (right s)) g) (price-of (left (right (right s))) h)

shape-run : (γ : Envᴸ Three) (x y : Natᴸ) (S : Shape) (s : Supply) → run-sum (sum-of S) s ((γ , x) , y) ≡ lifted (price-of s S) y
shape-run γ x y use        s = refl
shape-run γ x y (plus g h) s = both≡ (shape-run γ x y g (left (right s))) (shape-run γ x y h (left (right (right s))))
  where
  both≡ : {a a′ b b′ : Natᴸ} → a ≡ a′ → b ≡ b′ → (left s +ᴸ a) b ≡ (left s +ᴸ a′) b′
  both≡ refl refl = refl

private
  +0 : (m : Nat) → m ≡ (m + 0)
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  +suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +suc zero    n = refl
  +suc (suc m) n = cong suc (+suc m n)

  -- (m + n) + y = (m + y) + n
  swapped : (m n y : Nat) → ((m + n) + y) ≡ ((m + y) + n)
  swapped (suc m) n       y = cong suc (swapped m n y)
  swapped zero    zero    y = +0 y
  swapped zero    (suc n) y = trans (cong suc (swapped zero n y)) (sym (+suc y n))

  times-0 : (y : Nat) → (y ×ⁿ 0) ≡ 0
  times-0 zero    = refl
  times-0 (suc y) = trans (sym (+0 (y ×ⁿ 0))) (times-0 y)

  +≡ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → (a + b) ≡ (a′ + b′)
  +≡ refl refl = refl

times-+ : (y m n : Nat) → (y ×ⁿ (m + n)) ≡ ((y ×ⁿ m) + (y ×ⁿ n))
times-+ y zero    n = cong (_+ (y ×ⁿ n)) (sym (times-0 y))
times-+ y (suc m) n = trans (times-suc y (m + n)) (trans (cong (_+ y) (times-+ y m n)) (trans (swapped (y ×ⁿ m) (y ×ⁿ n) y) (cong (_+ (y ×ⁿ n)) (sym (times-suc y m)))))

shape-value : (S : Shape) (s : Supply) (y : Nat) → value (price-of s S) y ≡ (y ×ⁿ uses-of S)
shape-value use        s y = sym (times-1 y)
shape-value (plus g h) s y = trans (+≡ (shape-value g _ y) (shape-value h _ y)) (sym (times-+ y (uses-of g) (uses-of h)))

------------------------------------------------------------------------
-- 2. Any shape with 3 + q uses gives the outcome of the product with q.

private
  -- As in CA33C.Right, which keeps them private
  g₁ g₂ g₃ from-test in-price outer inner : Supply
  from-test = left (right (right (right (left []))))
  in-price  = left (right (right from-test))
  g₁ = left (right (right (left [])))
  g₂ = left (left (right (right (right (left [])))))
  g₃ = left (left (right (right from-test)))
  outer = left (left (right (right in-price)))
  inner = left (right (right in-price))

  three : Price
  three = add (left (left (right inner))) the-draw (add (left (left (right (right (left (right inner)))))) the-draw the-draw)

  shape-tree : (S : Shape) (t b c : Nat) → tree (offer-with (sum-of S)) start (numbers t b c) ≡ problem for-x for-y t b c g₁ g₂ g₃ (price-of inner S)
  shape-tree S t b c = cong (λ a → observePair (settledᴸ g₁ (minusᴸ g₂ (numᴸ t) ((g₃ +ᴸ X) a)) (pairᴸ X Y))) (shape-run (numbers t b c) X Y S inner)
    where
    X = upToᴸ for-x (numᴸ b)
    Y = upToᴸ for-y (numᴸ c)

  three-and : (q y : Nat) → (y ×ⁿ (3 + q)) ≡ ((y + (y + y)) + (y ×ⁿ q))
  three-and q y = trans (times-+ y 3 q) (cong (_+ (y ×ⁿ q)) (trans (times-+ y 1 2) (+≡ (times-1 y) (trans (times-+ y 1 1) (+≡ (times-1 y) (times-1 y))))))

shape-search : (S : Shape) (q : Nat) → uses-of S ≡ (3 + q) → (t b c fuel : Nat) (δ : Decisions)
             → search fuel δ (tree (offer-with (sum-of S)) start (numbers t b c)) ≡ ordinary-after t b c q fuel δ
shape-search S q e t b c fuel δ = trans (cong (search fuel δ) (shape-tree S t b c))
  (alike for-x for-y t b c g₁ g₂ g₃ g₁ g₂ g₃ (price-of inner S) (add outer three (times (left (left (right (right inner)))) the-draw q))
    (λ y → trans (shape-value S inner y) (trans (cong (y ×ⁿ_) e) (three-and q y))) fuel δ)

any-shape : (g : Sum Five) (S : Shape) → g ≡ sum-of S → (q : Nat) → uses-of S ≡ (3 + q) → (k t b c fuel : Nat) (δ : Decisions)
          → ask-with-after g k t b c fuel δ ≡ ordinary-after t b c q fuel δ
any-shape _ S refl q e k t b c fuel δ =
  trans (chain-after-right (offer-with (sum-of S)) start (numbers t b c) (drawn t b c) (chain-with (sum-of S) t b c) k fuel δ) (shape-search S q e t b c fuel δ)

any-shape-fresh : (g : Sum Five) (S : Shape) → g ≡ sum-of S → (q : Nat) → uses-of S ≡ (3 + q) → (k t b c fuel : Nat)
                → ask-with g k t b c fuel ≡ ask-charged t b c q fuel
any-shape-fresh _ S refl q e k t b c fuel =
  trans (chain-right (offer-with (sum-of S)) start (numbers t b c) (drawn t b c) (chain-with (sum-of S) t b c) k fuel) (shape-search S q e t b c fuel [])

------------------------------------------------------------------------
-- 3. The balanced sum has the right number of uses.

private
  half-on : (k m : Nat) → div-helper (suc k) 1 m 1 ≡ suc (div-helper k 1 m 1)
  half-on k zero          = refl
  half-on k (suc zero)    = refl
  half-on k (suc (suc m)) = half-on (suc k) m

  as-number : Bool → Nat
  as-number true  = 1
  as-number false = 0

  halves : (m : Nat) → (as-number (odd m) + (half m + half m)) ≡ m
  halves zero          = refl
  halves (suc zero)    = refl
  halves (suc (suc m)) = trans (cong (λ h → as-number (odd m) + (h + h)) (half-on 0 m))
    (trans (trans (cong (as-number (odd m) +_) (cong suc (+suc (half m) (half m)))) (trans (+suc (as-number (odd m)) _) (cong suc (+suc (as-number (odd m)) _)))) (cong (λ n → suc (suc n)) (halves m)))

  half-below : (m : Nat) → half m ≤ m
  half-below m = subst (half m ≤_) (halves m) (more (as-number (odd m)) (half m) (half m))
    where
    first : (a b : Nat) → a ≤ (a + b)
    first zero    b = tt
    first (suc a) b = first a b
    up : (a b c : Nat) → a ≤ b → a ≤ (c + b)
    up a b zero    p = p
    up a b (suc c) p = ≤-suc a (c + b) (up a b c p)
    more : (c a b : Nat) → a ≤ (c + (a + b))
    more c a b = up a (a + b) c (first a b)

  extra-shape : Bool → Shape → Shape
  extra-shape true  S = plus use S
  extra-shape false S = S

  extra-same : (o : Bool) (S : Shape) → one-extra o (sum-of S) ≡ sum-of (extra-shape o S)
  extra-same true  S = refl
  extra-same false S = refl

  extra-uses : (o : Bool) (S : Shape) → uses-of (extra-shape o S) ≡ (as-number o + uses-of S)
  extra-uses true  S = refl
  extra-uses false S = refl

many-shape : (d n : Nat) → Shape
many-shape _       zero    = use
many-shape zero    (suc m) = use
many-shape (suc d) (suc m) = extra-shape (odd m) (plus (many-shape d (half m)) (many-shape d (half m)))

many-same : (d n : Nat) → many d n ≡ sum-of (many-shape d n)
many-same zero    zero    = refl
many-same (suc d) zero    = refl
many-same zero    (suc m) = refl
many-same (suc d) (suc m) = trans (cong (λ g → one-extra (odd m) (twice g)) (many-same d (half m))) (extra-same (odd m) _)

many-uses : (d n : Nat) → n ≤ d → uses-of (many-shape d n) ≡ suc n
many-uses zero    zero    p = refl
many-uses (suc d) zero    p = refl
many-uses (suc d) (suc m) p =
  trans (extra-uses (odd m) (plus S S))
  (trans (cong (λ u → as-number (odd m) + (u + u)) (many-uses d (half m) (≤-plus (half m) m d (half-below m) p)))
  (trans (trans (cong (as-number (odd m) +_) (cong suc (+suc (half m) (half m)))) (trans (+suc (as-number (odd m)) _) (cong suc (+suc (as-number (odd m)) _)))) (cong (λ n → suc (suc n)) (halves m))))
  where
  S = many-shape d (half m)
  ≤-plus : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-plus zero    b       c       p q = tt
  ≤-plus (suc a) (suc b) (suc c) p q = ≤-plus a b c p q

balanced-shape : Nat → Shape
balanced-shape zero    = plus use (plus use use)
balanced-shape (suc q) = plus (plus use (plus use use)) (many-shape q q)

balanced-same : (q : Nat) → long-balanced q ≡ sum-of (balanced-shape q)
balanced-same zero    = refl
balanced-same (suc q) = cong ((at here ⊕ (at here ⊕ at here)) ⊕_) (many-same q q)

balanced-uses : (q : Nat) → uses-of (balanced-shape q) ≡ (3 + q)
balanced-uses zero    = refl
balanced-uses (suc q) = cong (3 +_) (many-uses q q (≤-refl q))

------------------------------------------------------------------------
-- 4. What a caller may rely on, for every charge, also 0, and every fuel and budget

module _ (k t b c q fuel : Nat) where

  balanced-right : ask-balanced k t b c q fuel ≡ ask-charged t b c q fuel
  balanced-right = any-shape-fresh _ (balanced-shape q) (balanced-same q) q (balanced-uses q) k t b c fuel

  balanced-after-right : (δ : Decisions) → ask-balanced-after k t b c q fuel δ ≡ ordinary-after t b c q fuel δ
  balanced-after-right = any-shape _ (balanced-shape q) (balanced-same q) q (balanced-uses q) k t b c fuel

  -- The same as CA33C's sum that grows to the right
  as-right-growing : ask-balanced k t b c q fuel ≡ ask-own k t b c q fuel
  as-right-growing = trans balanced-right (sym (right-growing k t b c q fuel))

  as-right-growing-after : (δ : Decisions) → ask-balanced-after k t b c q fuel δ ≡ ask-own-after k t b c q fuel δ
  as-right-growing-after δ = trans (balanced-after-right δ) (sym (right-growing-after k t b c q fuel δ))

  private
    either : {A : Set} (d : Bool) {a b r : A} → a ≡ r → b ≡ r → by d a b ≡ r
    either true  e e′ = e
    either false e e′ = e′

  -- The cap decides about the work and never about the outcome.
  capped-right : (cap : Nat) → ask-capped cap k t b c q fuel ≡ ask-charged t b c q fuel
  capped-right cap = either (cap < q) refl balanced-right

  capped-after-right : (cap : Nat) (δ : Decisions) → ask-capped-after cap k t b c q fuel δ ≡ ordinary-after t b c q fuel δ
  capped-after-right cap δ = either (cap < q) refl (balanced-after-right δ)
