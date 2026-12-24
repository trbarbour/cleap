{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12D, the arithmetic of the solver: the builtin test, difference and half,
-- each with the property by which the other modules use it.
module CA12D.Numbers where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import Agda.Builtin.Nat public using (_-_; _<_; _==_)
open import Agda.Builtin.Nat using (div-helper)

------------------------------------------------------------------------
-- Sums

+-zero : (m : Nat) → m + zero ≡ m
+-zero zero    = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : (m n : Nat) → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- The second summand changes places with the first.
+-swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
+-swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

twice : Nat → Nat
twice y = y + y

twice-suc : (y : Nat) → twice (suc y) ≡ suc (suc (twice y))
twice-suc y = cong suc (+-suc y y)

twice-injective : (x y : Nat) → twice x ≡ twice y → x ≡ y
twice-injective zero    zero    e = refl
twice-injective (suc x) (suc y) e = cong suc (twice-injective x y (cong (λ n → n - 2) (trans (sym (twice-suc x)) (trans e (twice-suc y)))))

+-cancel : (a : Nat) {b c : Nat} → a + b ≡ a + c → b ≡ c
+-cancel zero    e = e
+-cancel (suc a) e = +-cancel a (cong (λ n → n - 1) e)

------------------------------------------------------------------------
-- The order

not-above : (n : Nat) → suc n ≤ n → ⊥
not-above (suc n) p = not-above n p

reflexive : {m n : Nat} → m ≡ n → m ≤ n
reflexive {m} e = subst (m ≤_) e (≤-refl m)

+-mono : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono zero    zero    c d p q = q
+-mono zero    (suc b) c d p q = ≤-suc c (b + d) (+-mono zero b c d tt q)
+-mono (suc a) (suc b) c d p q = +-mono a b c d p q

or-less : (m n : Nat) → (m ≤ n) ⊎ (suc n ≤ m)
or-less zero    n       = inl tt
or-less (suc m) zero    = inr tt
or-less (suc m) (suc n) = or-less m n

strict : (m n : Nat) → m ≤ n → (m ≡ n → ⊥) → suc m ≤ n
strict zero    zero    p d = d refl
strict zero    (suc n) p d = tt
strict (suc m) (suc n) p d = strict m n p λ e → d (cong suc e)

------------------------------------------------------------------------
-- Tests, with the machine's comparison

leq : Nat → Nat → Bool
leq m n = m < suc n

Holds : Bool → Set
Holds true  = ⊤
Holds false = ⊥

Holds-prop : (b : Bool) (p q : Holds b) → p ≡ q
Holds-prop true p q = refl

leq→≤ : (m n : Nat) → Holds (leq m n) → m ≤ n
leq→≤ zero    n       h = tt
leq→≤ (suc m) (suc n) h = leq→≤ m n h

≤→leq : (m n : Nat) → m ≤ n → Holds (leq m n)
≤→leq zero    n       p = tt
≤→leq (suc m) (suc n) p = ≤→leq m n p

leq-yes : (m n : Nat) → m ≤ n → leq m n ≡ true
leq-yes zero    n       p = refl
leq-yes (suc m) (suc n) p = leq-yes m n p

leq-no : (m n : Nat) → suc n ≤ m → leq m n ≡ false
leq-no (suc m) zero    p = refl
leq-no (suc m) (suc n) p = leq-no m n p

leq-cancel : (k m n : Nat) → leq (k + m) (k + n) ≡ leq m n
leq-cancel zero    m n = refl
leq-cancel (suc k) m n = leq-cancel k m n

==-same : (m n : Nat) → m ≡ n → (m == n) ≡ true
==-same zero    zero    e = refl
==-same (suc m) (suc n) e = ==-same m n (cong (λ n → n - 1) e)

==-other : (m n : Nat) → (m ≡ n → ⊥) → (m == n) ≡ false
==-other zero    zero    d = ⊥-elim (d refl)
==-other zero    (suc n) d = refl
==-other (suc m) zero    d = refl
==-other (suc m) (suc n) d = ==-other m n λ e → d (cong suc e)

------------------------------------------------------------------------
-- Difference. The builtin one gives 0 where nothing is left, which is right for a
-- bound from below: `minus-least` has no premise. To get a number back one is needed.

minus-least : (t b z : Nat) → t ≤ b + z → (t - b) ≤ z
minus-least t       zero    z p = p
minus-least zero    (suc b) z p = tt
minus-least (suc t) (suc b) z p = minus-least t b z p

minus-bounds : (t b z : Nat) → (t - b) ≤ z → t ≤ b + z
minus-bounds t       zero    z p = p
minus-bounds zero    (suc b) z p = tt
minus-bounds (suc t) (suc b) z p = minus-bounds t b z p

minus-restores : (t z : Nat) → z ≤ t → (t - z) + z ≡ t
minus-restores t       zero    p = +-zero t
minus-restores (suc t) (suc z) p = trans (+-suc (t - z) z) (cong suc (minus-restores t z p))

plus-minus : (z x : Nat) → (z + x) - z ≡ x
plus-minus zero    x = refl
plus-minus (suc z) x = plus-minus z x

suc-minus : (m n : Nat) → n ≤ m → suc m - n ≡ suc (m - n)
suc-minus m       zero    p = refl
suc-minus (suc m) (suc n) p = suc-minus m n p

none-left : (m n : Nat) → m ≤ n → m - n ≡ zero
none-left zero    zero    p = refl
none-left zero    (suc n) p = refl
none-left (suc m) (suc n) p = none-left m n p

------------------------------------------------------------------------
-- Half, by the machine's division

halve : Nat → Nat
halve n = div-helper 0 1 n 1

halve-step : (n : Nat) → halve (suc (suc n)) ≡ suc (halve n)
halve-step = later 0
  where
  later : (k n : Nat) → div-helper (suc k) 1 n 1 ≡ suc (div-helper k 1 n 1)
  later k zero          = refl
  later k (suc zero)    = refl
  later k (suc (suc n)) = later (suc k) n

-- The greatest y with 2 y ≤ t.
halve-greatest : (y t : Nat) → twice y ≤ t → y ≤ halve t
halve-greatest zero    t             p = tt
halve-greatest (suc y) (suc zero)    p = subst (_≤ 0) (+-suc y y) p
halve-greatest (suc y) (suc (suc t)) p = subst (suc y ≤_) (sym (halve-step t))
  (halve-greatest y t (subst (_≤ suc t) (+-suc y y) p))

halve-fits : (y t : Nat) → y ≤ halve t → twice y ≤ t
halve-fits zero    t             p = tt
halve-fits (suc y) (suc (suc t)) p = subst (_≤ suc t) (sym (+-suc y y))
  (halve-fits y t (subst (suc y ≤_) (halve-step t) p))

-- `halve (suc d)` is half of d rounded up: the least y with d ≤ 2 y.
halve-least : (d y : Nat) → d ≤ twice y → halve (suc d) ≤ y
halve-least zero          y       p = tt
halve-least (suc zero)    (suc y) p = tt
halve-least (suc (suc d)) (suc y) p = subst (_≤ suc y) (sym (halve-step (suc d)))
  (halve-least d y (subst (suc d ≤_) (+-suc y y) p))

halve-covers : (d y : Nat) → halve (suc d) ≤ y → d ≤ twice y
halve-covers zero          y       p = tt
halve-covers (suc zero)    (suc y) p = tt
halve-covers (suc (suc d)) y       p = from-suc y (subst (_≤ y) (halve-step (suc d)) p)
  where
  from-suc : (y : Nat) → suc (halve (suc d)) ≤ y → suc (suc d) ≤ twice y
  from-suc (suc y) p = subst (suc d ≤_) (sym (+-suc y y)) (halve-covers d y p)

halve-even : (k : Nat) → halve (twice k) ≡ k
halve-even zero    = refl
halve-even (suc k) = trans (cong halve (twice-suc k)) (trans (halve-step (twice k)) (cong suc (halve-even k)))

halve-odd : (k : Nat) → halve (suc (twice k)) ≡ k
halve-odd zero    = refl
halve-odd (suc k) = trans (cong (λ n → halve (suc n)) (twice-suc k)) (trans (halve-step (suc (twice k))) (cong suc (halve-odd k)))

------------------------------------------------------------------------
-- What x leaves of t is a double, or it isn't

paired : (x t : Nat) → (Σ Nat λ k → x + twice k ≡ t) ⊎ ((y : Nat) → x + twice y ≡ t → ⊥)
paired (suc x) zero    = inr λ y ()
paired (suc x) (suc t) with paired x t
... | inl (k , e) = inl (k , cong suc e)
... | inr d       = inr λ y e → d y (cong (λ n → n - 1) e)
paired zero    zero       = inl (0 , refl)
paired zero    (suc zero) = inr λ { zero () ; (suc y) e → 1≢ (trans (sym (twice-suc y)) e) }
  where
  1≢ : {n : Nat} → suc (suc n) ≡ 1 → ⊥
  1≢ ()
paired zero    (suc (suc t)) with paired zero t
... | inl (k , e) = inl (suc k , trans (twice-suc k) (cong (λ n → suc (suc n)) e))
... | inr d       = inr λ { zero () ; (suc y) e → d y (cong (λ n → n - 2) (trans (sym (twice-suc y)) e)) }
