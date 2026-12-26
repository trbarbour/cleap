{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N: the answers are the kept pairs along one line, in the order of the search,
-- for every target, both bounds and every fuel. A pair is kept if both numbers are within
-- their bounds and the fuel pays for it. That condition is symmetric.
module CA23N.Order where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10F.Closed using (walk; single)
open import CA11H.Closed using (only-if)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign)
open import CA23N.Closed using (expected)
open import CA23N.Line

also : Bool → Bool → Bool
also true  q = q
also false _ = false

kept-if : Bool → Nat × Nat → List (Nat × Nat)
kept-if true  v = v ∷ []
kept-if false v = []

-- The search pays b - x and c - y, and one unit more for each number that isn't 0.
paid-for : (b c m x y : Nat) → Bool
paid-for b c m x y = ((b + c) + (sign x + sign y)) ≤ᵇ (m + (x + y))

cell : (b c m : Nat) → Cell
cell b c m x y = kept-if (also (x ≤ᵇ b) (also (y ≤ᵇ c) (paid-for b c m x y))) (x , y)

------------------------------------------------------------------------
-- The condition is symmetric.

private
  also-turn : (p q r : Bool) → also p (also q r) ≡ also q (also p r)
  also-turn true  q     r = refl
  also-turn false true  r = refl
  also-turn false false r = refl

  one-or-none : (d : Bool) (v : Nat × Nat) → exchanged (kept-if d v) ≡ kept-if d (swap v)
  one-or-none true  v = refl
  one-or-none false v = refl

paid-turned : (b c m x y : Nat) → paid-for b c m x y ≡ paid-for c b m y x
paid-turned b c m x y = trans (cong (λ n → (n + (sign x + sign y)) ≤ᵇ (m + (x + y))) (+-comm b c))
  (trans (cong (λ n → ((c + b) + n) ≤ᵇ (m + (x + y))) (+-comm (sign x) (sign y))) (cong (λ n → ((c + b) + (sign y + sign x)) ≤ᵇ (m + n)) (+-comm x y)))

cell-turned : (b c m x y : Nat) → exchanged (cell b c m x y) ≡ cell c b m y x
cell-turned b c m x y = trans (one-or-none _ (x , y)) (cong (λ d → kept-if d (y , x))
  (trans (also-turn (x ≤ᵇ b) (y ≤ᵇ c) _) (cong (λ r → also (y ≤ᵇ c) (also (x ≤ᵇ b) r)) (paid-turned b c m x y))))

------------------------------------------------------------------------
-- Tests

private
  same-test : (m n k l : Nat) → (m ≤ n → k ≤ l) → (k ≤ l → m ≤ n) → (m ≤ᵇ n) ≡ (k ≤ᵇ l)
  same-test m n k l f g = by (m ≤ᵇ n) (tested m n)
    where
    by : (d : Bool) → Means m n d → d ≡ (k ≤ᵇ l)
    by true  p = sym (test-true k l (f p))
    by false p = sym (test-false k l (over (k ≤ᵇ l) (tested k l)))
      where
      over : (d : Bool) → Means k l d → suc l ≤ k
      over true  q = ⊥-elim (never n (≤-trans (suc n) m n p (g q)))
      over false q = q

  -- The same number added on both sides
  shifted : (k m n m′ n′ : Nat) → k + m ≡ m′ → k + n ≡ n′ → (m ≤ᵇ n) ≡ (m′ ≤ᵇ n′)
  shifted zero    m n m′ n′ refl refl = refl
  shifted (suc k) m n m′ n′ refl refl = shifted k m n (k + m) (k + n) refl refl

  joined : {A : Set} (o q : Outcome A) → answers (join o q) ≡ (answers o ++ answers q)
  joined (outcome _ _) (outcome _ _) = refl

  same-sum : {A : Set} (w x x′ : Nat) (o : Outcome A) → only-if (w + x) (w + x′) o ≡ only-if x x′ o
  same-sum zero    x x′ o = refl
  same-sum (suc w) x x′ o = same-sum w x x′ o

  hit : {A : Set} (x : Nat) (o : Outcome A) → only-if x x o ≡ o
  hit zero    o = refl
  hit (suc x) o = hit x o

  miss : {A : Set} (x x′ : Nat) (o : Outcome A) → (x ≡ x′ → ⊥) → only-if x x′ o ≡ outcome [] exhausted
  miss zero    zero     o n = ⊥-elim (n refl)
  miss zero    (suc x′) o n = refl
  miss (suc x) zero     o n = refl
  miss (suc x) (suc x′) o n = miss x x′ o λ e → n (cong suc e)

  less : (t k : Nat) → suc t ≤ k → t ≡ k → ⊥
  less t k p refl = never t p

  same : (m n : Nat) → (m ≡ n) ⊎ (m ≡ n → ⊥)
  same zero    zero    = inl refl
  same zero    (suc n) = inr λ ()
  same (suc m) zero    = inr λ ()
  same (suc m) (suc n) = next (same m n)
    where
    next : (m ≡ n) ⊎ (m ≡ n → ⊥) → (suc m ≡ suc n) ⊎ (suc m ≡ suc n → ⊥)
    next (inl e) = inl (cong suc e)
    next (inr h) = inr λ e → h (+-cancel 1 e)

------------------------------------------------------------------------
-- The second draw, for one x

seconds : (t f c x : Nat) → List (Nat × Nat)
seconds t f c x = answers (walk f c λ y _ → only-if t (x + y) (single (x , y)))

private
  head : (t f c x : Nat) → seconds t (suc f) (suc c) x ≡ (answers (only-if t (x + suc c) (single (x , suc c))) ++ seconds t f c x)
  head t f c x = joined (only-if t (x + suc c) (single (x , suc c))) (walk f c λ y _ → only-if t (x + y) (single (x , y)))

  fails : (p : Bool) {q : Bool} {v : Nat × Nat} → q ≡ false → [] ≡ kept-if (also p q) v
  fails true  refl = refl
  fails false _    = refl

  holds : {p q : Bool} {v : Nat × Nat} → p ≡ true → q ≡ true → kept-if (also p q) v ≡ v ∷ []
  holds refl refl = refl

  out : {p q : Bool} {v : Nat × Nat} → p ≡ false → kept-if (also p q) v ≡ []
  out refl = refl

-- If y makes the target, it is found if it is within the bound and the fuel reaches it.
one-found : (f c x y : Nat) → seconds (x + y) f c x ≡ kept-if (also (y ≤ᵇ c) ((c + sign y) ≤ᵇ (f + y))) (x , y)
one-found f       zero    x zero    = cong answers (hit (x + 0) (single (x , 0)))
one-found f       zero    x (suc y) = cong answers (same-sum x (suc y) 0 (single (x , 0)))
one-found zero    (suc c) x zero    = refl
one-found zero    (suc c) x (suc y) = nothing-there (y ≤ᵇ c) (tested y c)
  where
  nothing-there : (p : Bool) → Means y c p → [] ≡ kept-if (also p ((c + 1) ≤ᵇ y)) (x , suc y)
  nothing-there false _ = refl
  nothing-there true  l = fails true (test-false (c + 1) y (subst (suc y ≤_) (+-comm 1 c) l))
one-found (suc f) (suc c) x y       = by (same y (suc c))
  where
  by : (y ≡ suc c) ⊎ (y ≡ suc c → ⊥) → seconds (x + y) (suc f) (suc c) x ≡ kept-if (also (y ≤ᵇ suc c) ((suc c + sign y) ≤ᵇ (suc f + y))) (x , y)
  by (inl refl) = trans (head (x + suc c) f c x)
    (trans (cong (_++ seconds (x + suc c) f c x) (cong answers (hit (x + suc c) (single (x , suc c)))))
    (trans (cong ((x , suc c) ∷_) (trans (one-found f c x (suc c)) (out (test-false (suc c) c (≤-refl c)))))
           (sym (holds (test-true c c (≤-refl c)) (test-true (c + 1) (f + suc c) (subst (_≤ f + suc c) (+-comm 1 c) (more f (suc c))))))))
  by (inr n) = trans (head (x + y) f c x)
    (trans (cong (_++ seconds (x + y) f c x) (cong answers (trans (same-sum x y (suc c) _) (miss y (suc c) _ n))))
    (trans (one-found f c x y) (cong (λ d → kept-if (also d ((c + sign y) ≤ᵇ (f + y))) (x , y)) (same-test y c y (suc c) (≤-suc y c) (lower (splits y (suc c)))))))
    where
    lower : (y ≤ suc c → (y ≡ suc c) ⊎ (suc y ≤ suc c)) → y ≤ suc c → y ≤ c
    lower s l = pick (s l)
      where
      pick : (y ≡ suc c) ⊎ (suc y ≤ suc c) → y ≤ c
      pick (inl e) = ⊥-elim (n e)
      pick (inr q) = q

-- If x alone is more than the target, there is nothing.
none-found : (t f c x : Nat) → suc t ≤ x → seconds t f c x ≡ []
none-found t f c x l = by f c
  where
  off : (y : Nat) → only-if t (x + y) (single (x , y)) ≡ outcome [] exhausted
  off y = miss t (x + y) _ (less t (x + y) (≤-trans (suc t) x (x + y) l (subst (x ≤_) (+-comm y x) (more y x))))
  by : (f c : Nat) → seconds t f c x ≡ []
  by f       zero    = cong answers (off 0)
  by zero    (suc c) = refl
  by (suc f) (suc c) = trans (head t f c x) (trans (cong (λ o → answers o ++ seconds t f c x) (off (suc c))) (by f c))

------------------------------------------------------------------------
-- The first draw

module _ (b c m : Nat) where

  private
    step : (t f n : Nat) → answers (expected t (suc n) c (suc f)) ≡ (seconds t f c (suc n) ++ answers (expected t n c f))
    step t f n = joined (walk f c λ y _ → only-if t (suc n + y) (single (suc n , y))) (expected t n c f)

  -- An empty cell, if the pair is within the bounds and the fuel is short
  short : (x y : Nat) → (y ≤ c → suc (m + (x + y)) ≤ (b + c) + (sign x + sign y)) → cell b c m x y ≡ []
  short x y h = by (x ≤ᵇ b) (y ≤ᵇ c) (tested y c)
    where
    by : (p q : Bool) → Means y c q → kept-if (also p (also q (paid-for b c m x y))) (x , y) ≡ []
    by false q     _ = refl
    by true  false _ = refl
    by true  true  l = sym (fails true (test-false ((b + c) + (sign x + sign y)) (m + (x + y)) (h l)))

  -- Without fuel, and with some of the first draw left, nothing can be paid for.
  starved : (n x y : Nat) → b ≡ m + suc n → x ≤ suc n → line (cell b c m) x y ≡ []
  starved n x y e l = by x y l
    where
    under : (x y : Nat) → x ≤ suc n → y ≤ c → suc (m + (x + y)) ≤ (b + c) + (sign x + sign y)
    under zero    y l k = ≤-trans (suc (m + y)) (b + c) ((b + c) + sign y)
      (subst (_≤ b + c) (+-suc m y) (subst (λ z → m + suc y ≤ z + c) (sym e) (subst (m + suc y ≤_) (arrange (m ∷ suc n ∷ c ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 0 ⊕ # 1 ⊕ # 2) refl)
        (+-mono m m (suc y) (suc n + c) (≤-refl m) (≤-trans y c (n + c) k (more n c))))))
      (subst (b + c ≤_) (+-comm (sign y) (b + c)) (more (sign y) (b + c)))
    under (suc x) y l k = subst (_≤ (b + c) + (1 + sign y)) (arrange (1 ∷ m ∷ suc x ∷ y ∷ []) (((# 1 ⊕ # 2) ⊕ # 3) ⊕ # 0) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) refl)
      (+-mono ((m + suc x) + y) (b + c) 1 (1 + sign y) (+-mono (m + suc x) b y c (subst (m + suc x ≤_) (sym e) (+-mono m m (suc x) (suc n) (≤-refl m) l)) k) tt)
    by : (x y : Nat) → x ≤ suc n → line (cell b c m) x y ≡ []
    by zero    y l = short 0 y (under 0 y l)
    by (suc x) y l = trans (cong (_++ line (cell b c m) x (suc y)) (short (suc x) y (under (suc x) y l))) (by x (suc y) (≤-suc x n l))

  -- From an x within its bound, with y for the rest of the target. What is left of the fuel
  -- is what the numbers above x haven't used.
  walked : (n f y : Nat) → n ≤ b → f + b ≡ m + n → answers (expected (n + y) n c f) ≡ line (cell b c m) n y
  walked zero    f y l e = trans (one-found f c 0 y) (cong (λ q → kept-if (also (y ≤ᵇ c) q) (0 , y)) (shifted b (c + sign y) (f + y) ((b + c) + sign y) (m + y)
    (sym (+-assoc b c (sign y))) (trans (arrange (b ∷ f ∷ y ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ # 0 ⊕ # 2) refl) (cong (_+ y) (trans e (+-zero m))))))
  walked (suc n) zero    y l e = sym (starved n (suc n) y e (≤-refl n))
  walked (suc n) (suc f) y l e = trans (step (suc n + y) f n)
    (trans (cong (_++ answers (expected (suc n + y) n c f)) (trans (one-found f c (suc n) y) here))
           (cong (cell b c m (suc n) y ++_) (trans (cong (λ t → answers (expected t n c f)) (sym (+-suc n y)))
             (walked n f (suc y) (≤-trans n (suc n) b (≤-suc n n (≤-refl n)) l) (+-cancel 1 (trans e (+-suc m n)))))))
    where
    here : kept-if (also (y ≤ᵇ c) ((c + sign y) ≤ᵇ (f + y))) (suc n , y) ≡ cell b c m (suc n) y
    here = trans
      (cong (λ q → kept-if (also (y ≤ᵇ c) q) (suc n , y)) (shifted (suc b) (c + sign y) (f + y) ((b + c) + (1 + sign y)) (m + (suc n + y))
        (arrange (1 ∷ b ∷ c ∷ sign y ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ # 3)) (# 1 ⊕ # 2 ⊕ (# 0 ⊕ # 3)) refl)
        (trans (arrange (1 ∷ b ∷ f ∷ y ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ # 3)) (# 0 ⊕ # 2 ⊕ # 1 ⊕ # 3) refl) (trans (cong (_+ y) e) (+-assoc m (suc n) y)))))
      (cong (λ p → kept-if (also p (also (y ≤ᵇ c) (paid-for b c m (suc n) y))) (suc n , y)) (sym (test-true (suc n) b l)))

  -- Numbers above the target give nothing.
  walked-to : (k n f : Nat) → k + n ≤ b → f + b ≡ m + (k + n) → answers (expected n (k + n) c f) ≡ line (cell b c m) n 0
  walked-to zero    n f       l e = trans (cong (λ t → answers (expected t n c f)) (sym (+-zero n))) (walked n f 0 l e)
  walked-to (suc k) n zero    l e = sym (starved (k + n) n 0 e (≤-trans n (k + n) (suc (k + n)) (more k n) (≤-suc (k + n) (k + n) (≤-refl (k + n)))))
  walked-to (suc k) n (suc f) l e = trans (step n f (k + n))
    (trans (cong (_++ answers (expected n (k + n) c f)) (none-found n f c (suc (k + n)) (more k n)))
           (walked-to k n f (≤-trans (k + n) (suc (k + n)) b (≤-suc (k + n) (k + n) (≤-refl (k + n))) l) (+-cancel 1 (trans e (+-suc m (k + n))))))

  -- Above the bound the line has nothing.
  skipped : (k y : Nat) → line (cell b c m) (k + b) y ≡ line (cell b c m) b (k + y)
  skipped zero    y = refl
  skipped (suc k) y = trans (cong (_++ line (cell b c m) (k + b) (suc y)) (out (test-false (suc (k + b)) b (more k b))))
    (trans (skipped k (suc y)) (cong (line (cell b c m) b) (+-suc k y)))

-- For every target, both bounds and every fuel
in-order : (t b c m : Nat) → answers (expected t b c m) ≡ line (cell b c m) t 0
in-order t b c m = by (t ≤ᵇ b) (tested t b)
  where
  by : (d : Bool) → Means t b d → answers (expected t b c m) ≡ line (cell b c m) t 0
  by true  l = start (rest t b l)
    where
    start : (Σ Nat λ k → t + k ≡ b) → answers (expected t b c m) ≡ line (cell b c m) t 0
    start (k , e) = subst (λ a → answers (expected t a c m) ≡ line (cell b c m) t 0) here
      (walked-to b c m k t m (subst (_≤ b) (sym here) (≤-refl b)) (cong (m +_) (sym here)))
      where
      here : k + t ≡ b
      here = trans (+-comm k t) e
  by false l = start (rest b t (≤-trans b (suc b) t (≤-suc b b (≤-refl b)) l))
    where
    start : (Σ Nat λ k → b + k ≡ t) → answers (expected t b c m) ≡ line (cell b c m) t 0
    start (k , refl) = trans (walked b c m b m k (≤-refl b) refl)
      (sym (trans (cong (λ n → line (cell b c m) n 0) (+-comm b k)) (trans (skipped b c m k 0) (cong (line (cell b c m) b) (+-zero k)))))

-- Exchanged draws: the same line from its other end
expected-exchanged : (t b c m : Nat) → answers (expected t c b m) ≡ exchanged (answers (expected t b c m))
expected-exchanged t b c m = trans (in-order t c b m) (trans (sym (line-exchanged (cell b c m) (cell c b m) (cell-turned b c m) t)) (cong exchanged (sym (in-order t b c m))))
