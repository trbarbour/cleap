{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the arithmetic: sums rearranged by a checked normal form, the machine's
-- tests, difference and quotient, each with the property by which it is used later.
module CA13D.Arithmetic where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import Agda.Builtin.Nat public using (_-_; _*_; _<_)
open import Agda.Builtin.Nat using (div-helper)

------------------------------------------------------------------------
-- Two sums of the same numbers. `arrange` compares the sorted lists of their places.

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-zero : (a : Nat) → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : (a b : Nat) → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

private
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

infixl 6 _⊕_
data Sum : Set where
  # : Nat → Sum
  _⊕_ : Sum → Sum → Sum

at : List Nat → Nat → Nat
at []       i       = 0
at (n ∷ ns) zero    = n
at (n ∷ ns) (suc i) = at ns i

value : List Nat → Sum → Nat
value ρ (# i)   = at ρ i
value ρ (a ⊕ b) = value ρ a + value ρ b

private
  total : List Nat → List Nat → Nat
  total ρ []       = 0
  total ρ (i ∷ is) = at ρ i + total ρ is

  insert : Nat → List Nat → List Nat
  place  : Bool → Nat → Nat → List Nat → List Nat
  insert i []       = i ∷ []
  insert i (j ∷ js) = place (j < i) i j js
  place true  i j js = j ∷ insert i js
  place false i j js = i ∷ j ∷ js

  collect : Sum → List Nat → List Nat
  collect (# i)   is = insert i is
  collect (a ⊕ b) is = collect a (collect b is)

  insert-total : (ρ : List Nat) (i : Nat) (js : List Nat) → total ρ (insert i js) ≡ at ρ i + total ρ js
  place-total  : (b : Bool) (ρ : List Nat) (i j : Nat) (js : List Nat) → total ρ (place b i j js) ≡ at ρ i + (at ρ j + total ρ js)
  insert-total ρ i []       = refl
  insert-total ρ i (j ∷ js) = place-total (j < i) ρ i j js
  place-total true  ρ i j js = trans (cong (at ρ j +_) (insert-total ρ i js)) (swap (at ρ j) (at ρ i) (total ρ js))
  place-total false ρ i j js = refl

  collect-total : (ρ : List Nat) (a : Sum) (is : List Nat) → total ρ (collect a is) ≡ value ρ a + total ρ is
  collect-total ρ (# i)   is = insert-total ρ i is
  collect-total ρ (a ⊕ b) is = trans (collect-total ρ a (collect b is))
    (trans (cong (value ρ a +_) (collect-total ρ b is)) (sym (+-assoc (value ρ a) (value ρ b) (total ρ is))))

arrange : (ρ : List Nat) (a b : Sum) → collect a [] ≡ collect b [] → value ρ a ≡ value ρ b
arrange ρ a b e = trans (sorted a) (trans (cong (total ρ) e) (sym (sorted b)))
  where
  sorted : (a : Sum) → value ρ a ≡ total ρ (collect a [])
  sorted a = sym (trans (collect-total ρ a []) (+-zero (value ρ a)))

------------------------------------------------------------------------
-- The order

reflexive : {m n : Nat} → m ≡ n → m ≤ n
reflexive {m} e = subst (m ≤_) e (≤-refl m)

never : (n : Nat) → suc n ≤ n → ⊥
never (suc n) p = never n p

+-mono : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono zero    zero    c d p q = q
+-mono zero    (suc b) c d p q = ≤-suc c (b + d) (+-mono zero b c d tt q)
+-mono (suc a) (suc b) c d p q = +-mono a b c d p q

more : (k n : Nat) → n ≤ k + n
more k n = +-mono 0 k n n tt (≤-refl n)

+-cancel : (k : Nat) {m n : Nat} → k + m ≡ k + n → m ≡ n
+-cancel zero    e = e
+-cancel (suc k) e = +-cancel k (cong (_- 1) e)

≤-cancel : (k m n : Nat) → k + m ≤ k + n → m ≤ n
≤-cancel zero    m n p = p
≤-cancel (suc k) m n p = ≤-cancel k m n p

-- What is missing from m to n.
rest : (m n : Nat) → m ≤ n → Σ Nat λ k → m + k ≡ n
rest zero    n       p = n , refl
rest (suc m) (suc n) p = let k , e = rest m n p in k , cong suc e

splits : (m n : Nat) → m ≤ n → (m ≡ n) ⊎ (suc m ≤ n)
splits zero    zero    p = inl refl
splits zero    (suc n) p = inr tt
splits (suc m) (suc n) p with splits m n p
... | inl e = inl (cong suc e)
... | inr q = inr q

------------------------------------------------------------------------
-- The machine's comparison, with what each answer means

_≤ᵇ_ : Nat → Nat → Bool
m ≤ᵇ n = m < suc n

Means : Nat → Nat → Bool → Set
Means m n true  = m ≤ n
Means m n false = suc n ≤ m

tested : (m n : Nat) → Means m n (m ≤ᵇ n)
tested zero    n       = tt
tested (suc m) zero    = tt
tested (suc m) (suc n) = again (m ≤ᵇ n) (tested m n)
  where
  again : (b : Bool) → Means m n b → Means (suc m) (suc n) b
  again true  p = p
  again false p = p

test-true : (m n : Nat) → m ≤ n → (m ≤ᵇ n) ≡ true
test-true m n p = by (m ≤ᵇ n) (tested m n)
  where
  by : (b : Bool) → Means m n b → b ≡ true
  by true  _ = refl
  by false q = ⊥-elim (never n (≤-trans (suc n) m n q p))

test-false : (m n : Nat) → suc n ≤ m → (m ≤ᵇ n) ≡ false
test-false m n p = by (m ≤ᵇ n) (tested m n)
  where
  by : (b : Bool) → Means m n b → b ≡ false
  by true  q = ⊥-elim (never n (≤-trans (suc n) m n p q))
  by false _ = refl

choose : {A : Set} → Bool → A → A → A
choose true  a b = a
choose false a b = b

smaller : Nat → Nat → Nat
smaller m n = choose (m ≤ᵇ n) m n

smaller-fits : (m n y : Nat) → y ≤ smaller m n → (y ≤ m) × (y ≤ n)
smaller-fits m n y = by (m ≤ᵇ n) (tested m n)
  where
  by : (b : Bool) → Means m n b → y ≤ choose b m n → (y ≤ m) × (y ≤ n)
  by true  p   q = q , ≤-trans y m n q p
  by false p q = ≤-trans y n m q (≤-trans n (suc n) m (≤-suc n n (≤-refl n)) p) , q

smaller-greatest : (m n y : Nat) → y ≤ m → y ≤ n → y ≤ smaller m n
smaller-greatest m n y p q = by (m ≤ᵇ n)
  where
  by : (b : Bool) → y ≤ choose b m n
  by true  = p
  by false = q

------------------------------------------------------------------------
-- Difference. Only `restores` gets a number back, and it has a premise.

restores : (t b : Nat) → b ≤ t → b + (t - b) ≡ t
restores t       zero    p = refl
restores (suc t) (suc b) p = cong suc (restores t b p)

difference-least : (t b z : Nat) → t ≤ b + z → (t - b) ≤ z
difference-least t       zero    z p = p
difference-least zero    (suc b) z p = tt
difference-least (suc t) (suc b) z p = difference-least t b z p

difference-covers : (t b z : Nat) → (t - b) ≤ z → t ≤ b + z
difference-covers t       zero    z p = p
difference-covers zero    (suc b) z p = tt
difference-covers (suc t) (suc b) z p = difference-covers t b z p

nothing-left : (t b : Nat) → t ≤ b → t - b ≡ 0
nothing-left zero    zero    p = refl
nothing-left zero    (suc b) p = refl
nothing-left (suc t) (suc b) p = nothing-left t b p

------------------------------------------------------------------------
-- Products and the machine's quotient

*-suc : (y p : Nat) → y * suc p ≡ y + y * p
*-suc zero    p = refl
*-suc (suc y) p = cong suc (trans (cong (p +_) (*-suc y p)) (swap p y (y * p)))

*-mono : (q m n : Nat) → m ≤ n → m * q ≤ n * q
*-mono q zero    n       p = tt
*-mono q (suc m) (suc n) p = +-mono q q (m * q) (n * q) (≤-refl q) (*-mono q m n p)

twice : (y : Nat) → y * 2 ≡ y + y
twice y = trans (*-suc y 1) (cong (y +_) (trans (*-suc y 0) (trans (cong (y +_) (none y)) (+-zero y))))
  where
  none : (y : Nat) → y * 0 ≡ 0
  none zero    = refl
  none (suc y) = none y

-- n divided by m + 1, rounded down.
quotient : Nat → Nat → Nat
quotient n m = div-helper 0 m n m

private
  -- The machine's loop: of the current group of m + 1, `i` are counted and `j` + 1 are missing.
  Loop : (n k m i j : Nat) → Set
  Loop n k m i j = Σ Nat λ d → Σ Nat λ r → (div-helper k m n j ≡ k + d) × (n + i ≡ r + d * suc m) × (r ≤ m)

  loop : (n k m i j : Nat) → i + j ≡ m → Loop n k m i j
  loop zero    k m i j       e = 0 , i , sym (+-zero k) , sym (+-zero i) , subst (i ≤_) (trans (+-comm j i) e) (more j i)
  loop (suc n) k m i zero    e = full (loop n (suc k) m 0 m refl)
    where
    full : Loop n (suc k) m 0 m → Loop (suc n) k m i zero
    full (d , r , a , s , l) = suc d , r , trans a (sym (+-suc k d)) , trans (cong suc counted) (sym (+-suc r (m + d * suc m))) , l
      where
      counted : n + i ≡ r + (m + d * suc m)
      counted = trans (cong (n +_) (trans (sym (+-zero i)) e))
        (trans (cong (_+ m) (trans (sym (+-zero n)) s)) (arrange (r ∷ d * suc m ∷ m ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl))
  loop (suc n) k m i (suc j) e = next (loop n k m (suc i) j (trans (sym (+-suc i j)) e))
    where
    next : Loop n k m (suc i) j → Loop (suc n) k m i (suc j)
    next (d , r , a , s , l) = d , r , a , trans (sym (+-suc n i)) s , l

-- The two halves of the quotient's law. They hold for every number, so no remainder is needed later.
quotient-greatest : (n m y : Nat) → y * suc m ≤ n → y ≤ quotient n m
quotient-greatest n m y p = by (loop n 0 m 0 m refl)
  where
  by : Loop n 0 m 0 m → y ≤ quotient n m
  by (d , r , a , s , l) = subst (y ≤_) (sym a) (small (y ≤ᵇ d) (tested y d))
    where
    small : (b : Bool) → Means y d b → y ≤ d
    small true  q = q
    small false q = ⊥-elim (never n (subst (λ z → suc z ≤ n) (sym (trans (sym (+-zero n)) s))
      (≤-trans (suc (r + d * suc m)) (suc m + d * suc m) n (+-mono r m (d * suc m) (d * suc m) l (≤-refl (d * suc m)))
        (≤-trans (suc d * suc m) (y * suc m) n (*-mono (suc m) (suc d) y q) p))))

quotient-fits : (n m y : Nat) → y ≤ quotient n m → y * suc m ≤ n
quotient-fits n m y p = by (loop n 0 m 0 m refl)
  where
  by : Loop n 0 m 0 m → y * suc m ≤ n
  by (d , r , a , s , l) = subst (y * suc m ≤_) (sym (trans (sym (+-zero n)) s))
    (≤-trans (y * suc m) (d * suc m) (r + d * suc m) (*-mono (suc m) y d (subst (y ≤_) a p)) (more r (d * suc m)))

-- Rounded up: the least y whose multiple covers n.
roundup : Nat → Nat → Nat
roundup n m = quotient (n + m) m

roundup-least : (n m y : Nat) → n ≤ y * suc m → roundup n m ≤ y
roundup-least n m y p = by (roundup n m ≤ᵇ y) (tested (roundup n m) y)
  where
  by : (b : Bool) → Means (roundup n m) y b → roundup n m ≤ y
  by true  q = q
  by false q = ⊥-elim (never (n + m) (≤-trans (suc (n + m)) (suc y * suc m) (n + m)
    (subst (_≤ suc m + y * suc m) (cong suc (+-comm m n)) (+-mono m m n (y * suc m) (≤-refl m) p))
    (quotient-fits (n + m) m (suc y) q)))

roundup-covers : (n m y : Nat) → roundup n m ≤ y → n ≤ y * suc m
roundup-covers n m y p = by (n ≤ᵇ (y * suc m)) (tested n (y * suc m))
  where
  by : (b : Bool) → Means n (y * suc m) b → n ≤ y * suc m
  by true  q = q
  by false q = ⊥-elim (never y (≤-trans (suc y) (roundup n m) y (quotient-greatest (n + m) m (suc y)
    (subst (suc (m + y * suc m) ≤_) (+-comm m n)
      (subst (_≤ m + n) (+-suc m (y * suc m)) (+-mono m m (suc (y * suc m)) n (≤-refl m) q)))) p))
