{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: the arithmetic list is the list of CA21O's formula, for every target, both
-- bounds and EVERY fuel, in the same order. The formula (`expected`) walks both numbers down
-- with fuel. No tree and no source is mentioned here, and membership isn't used: the two
-- lists are followed side by side.
--
-- In between stands `chosen`. It looks at every number of twos from some y down to 0, and
-- keeps a payment if it has few enough ones and the fuel pays for it.
module CA23M.Order where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10F.Closed using (walk; single)
open import CA11H.Closed using (only-if)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign)
open import CA21O.Closed using (worth; expected)
open import CA23M.Direct

only : Bool → Bool → Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
only true  true  v vs = v ∷ vs
only true  false v vs = vs
only false _     v vs = vs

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

  second-fails : (p : Bool) {q : Bool} {v : Nat × Nat} {vs : List (Nat × Nat)} → q ≡ false → only p q v vs ≡ vs
  second-fails true  refl = refl
  second-fails false _    = refl

  first-fails : {p q : Bool} {v : Nat × Nat} {vs : List (Nat × Nat)} → p ≡ false → only p q v vs ≡ vs
  first-fails refl = refl

  both-hold : {p q : Bool} {v : Nat × Nat} {vs : List (Nat × Nat)} → p ≡ true → q ≡ true → only p q v vs ≡ v ∷ vs
  both-hold refl refl = refl

  only-same : {p p′ q q′ : Bool} {v : Nat × Nat} {vs : List (Nat × Nat)} → p ≡ p′ → q ≡ q′ → only p q v vs ≡ only p′ q′ v vs
  only-same refl refl = refl

  then-more : (p q : Bool) (v : Nat × Nat) (vs : List (Nat × Nat)) → (only p q v [] ++ vs) ≡ only p q v vs
  then-more true  true  v vs = refl
  then-more true  false v vs = refl
  then-more false q     v vs = refl

  joined : {A : Set} (o q : Outcome A) → answers (join o q) ≡ (answers o ++ answers q)
  joined (outcome _ _) (outcome _ _) = refl

  sign≤1 : (n : Nat) → sign n ≤ 1
  sign≤1 zero    = tt
  sign≤1 (suc n) = tt

------------------------------------------------------------------------
-- The guard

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

------------------------------------------------------------------------
-- The draw of the ones, for one number of twos

ones-for : (t f b y : Nat) → List (Nat × Nat)
ones-for t f b y = answers (walk f b λ x _ → only-if t (worth x y) (single (x , y)))

private
  head : (t f b y : Nat) → ones-for t (suc f) (suc b) y ≡ (answers (only-if t (worth (suc b) y) (single (suc b , y))) ++ ones-for t f b y)
  head t f b y = joined (only-if t (worth (suc b) y) (single (suc b , y))) (walk f b λ x _ → only-if t (worth x y) (single (x , y)))

-- If x ones make the target, they are found if there are as many and the fuel reaches them.
one-found : (f b x y : Nat) → ones-for (worth x y) f b y ≡ only (x ≤ᵇ b) ((b + sign x) ≤ᵇ (f + x)) (x , y) []
one-found f       zero    zero    y = cong answers (trans (same-sum (y + suc y) 0 0 _) refl)
one-found f       zero    (suc x) y = cong answers (same-sum (y + suc y) (suc x) 0 (single (0 , y)))
one-found zero    (suc b) zero    y = refl
one-found zero    (suc b) (suc x) y = sym (nothing-left′ (x ≤ᵇ b) (tested x b))
  where
  nothing-left′ : (p : Bool) → Means x b p → only p ((b + 1) ≤ᵇ x) (suc x , y) [] ≡ []
  nothing-left′ false _ = refl
  nothing-left′ true  l = second-fails true (test-false (b + 1) x (subst (suc x ≤_) (+-comm 1 b) l))
one-found (suc f) (suc b) x       y = by (splits′ x (suc b))
  where
  splits′ : (m n : Nat) → (m ≡ n) ⊎ (m ≡ n → ⊥)
  splits′ zero    zero    = inl refl
  splits′ zero    (suc n) = inr λ ()
  splits′ (suc m) zero    = inr λ ()
  splits′ (suc m) (suc n) = next (splits′ m n)
    where
    next : (m ≡ n) ⊎ (m ≡ n → ⊥) → (suc m ≡ suc n) ⊎ (suc m ≡ suc n → ⊥)
    next (inl e) = inl (cong suc e)
    next (inr h) = inr λ e → h (+-cancel 1 e)
  by : (x ≡ suc b) ⊎ (x ≡ suc b → ⊥) → ones-for (worth x y) (suc f) (suc b) y ≡ only (x ≤ᵇ suc b) ((suc b + sign x) ≤ᵇ (suc f + x)) (x , y) []
  by (inl refl) = trans (head (worth (suc b) y) f b y)
    (trans (cong (_++ ones-for (worth (suc b) y) f b y) (cong answers (hit (worth (suc b) y) (single (suc b , y)))))
    (trans (cong ((suc b , y) ∷_) (trans (one-found f b (suc b) y) (first-fails (test-false (suc b) b (≤-refl b)))))
           (sym (both-hold (test-true b b (≤-refl b)) (test-true (b + 1) (f + suc b) (subst (_≤ f + suc b) (+-comm 1 b) (more f (suc b))))))))
  by (inr n) = trans (head (worth x y) f b y)
    (trans (cong (_++ ones-for (worth x y) f b y) (cong answers (trans (same-sum (y + suc y) x (suc b) _) (miss x (suc b) _ n))))
    (trans (one-found f b x y) (only-same (same-test x b x (suc b) (≤-suc x b) (lower (splits x (suc b)))) refl)))
    where
    lower : (x ≤ suc b → (x ≡ suc b) ⊎ (suc x ≤ suc b)) → x ≤ suc b → x ≤ b
    lower s l = pick (s l)
      where
      pick : (x ≡ suc b) ⊎ (suc x ≤ suc b) → x ≤ b
      pick (inl e) = ⊥-elim (n e)
      pick (inr q) = q

-- If the twos and the fee are more than the target, there is nothing.
none-found : (t f b y : Nat) → suc t ≤ y + suc y → ones-for t f b y ≡ []
none-found t f b y l = by f b
  where
  off : (x : Nat) → only-if t (worth x y) (single (x , y)) ≡ outcome [] exhausted
  off x = miss t (worth x y) _ (less t (worth x y) (≤-trans (suc t) (y + suc y) (worth x y) l (subst (y + suc y ≤_) (+-comm x (y + suc y)) (more x (y + suc y)))))
  by : (f b : Nat) → ones-for t f b y ≡ []
  by f       zero    = cong answers (off 0)
  by zero    (suc b) = refl
  by (suc f) (suc b) = trans (head t f b y) (trans (cong (λ o → answers o ++ ones-for t f b y) (off (suc b))) (by f b))

------------------------------------------------------------------------
-- The draw of the twos

module _ (b c m : Nat) where

  chosen : (y x : Nat) → List (Nat × Nat)
  chosen zero    x = only (x ≤ᵇ b) (paid-for b c m 0 x) (x , 0) []
  chosen (suc y) x = only (x ≤ᵇ b) (paid-for b c m (suc y) x) (x , suc y) (chosen y (suc (suc x)))

  -- Too many ones here are too many with fewer twos.
  too-many : (y x : Nat) → suc b ≤ x → chosen y x ≡ []
  too-many zero    x l = first-fails (test-false x b l)
  too-many (suc y) x l = trans (first-fails (test-false x b l)) (too-many y (suc (suc x)) (≤-trans (suc b) x (suc (suc x)) l (≤-suc x (suc x) (≤-suc x x (≤-refl x)))))

  -- A payment with few enough ones for which the fuel is short isn't kept.
  dropped : (x : Nat) {q : Bool} {v : Nat × Nat} {vs : List (Nat × Nat)} → (x ≤ b → q ≡ false) → only (x ≤ᵇ b) q v vs ≡ vs
  dropped x {q} {v} {vs} h = by (x ≤ᵇ b) (tested x b)
    where
    by : (d : Bool) → Means x b d → only d q v vs ≡ vs
    by true  l = second-fails true (h l)
    by false _ = refl

  -- Without fuel, and with twos left to draw, nothing can be paid for.
  starved : (n y x : Nat) → c ≡ m + suc n → y ≤ suc n → chosen y x ≡ []
  starved n y x refl = by y x
    where
    all = b + (m + suc n)
    whole : all ≡ m + (b + suc n)
    whole = arrange (b ∷ m ∷ suc n ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl
    short : (y x : Nat) → y ≤ suc n → x ≤ b → (m + (x + y)) + 1 ≤ all + (sign x + sign y)
    short zero    x l k = subst (_≤ all + (sign x + 0)) (trans (arrange (m ∷ x ∷ 1 ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 0 ⊕ # 1 ⊕ # 2) refl) (cong (λ z → (m + z) + 1) (sym (+-zero x))))
      (≤-trans (m + (x + 1)) (m + (b + suc n)) (all + (sign x + 0)) (+-mono m m (x + 1) (b + suc n) (≤-refl m) (+-mono x b 1 (suc n) k tt))
        (subst (_≤ all + (sign x + 0)) whole (subst (all ≤_) (+-comm (sign x + 0) all) (more (sign x + 0) all))))
    short (suc y) x l k = +-mono (m + (x + suc y)) all 1 (sign x + 1)
      (subst (m + (x + suc y) ≤_) (sym whole) (+-mono m m (x + suc y) (b + suc n) (≤-refl m) (+-mono x b (suc y) (suc n) k l))) (more (sign x) 1)
    fails : (y x : Nat) → y ≤ suc n → x ≤ b → paid-for b c m y x ≡ false
    fails y x l k = test-false (all + (sign x + sign y)) (m + (x + y)) (subst (_≤ all + (sign x + sign y)) (+-comm (m + (x + y)) 1) (short y x l k))
    by : (y x : Nat) → y ≤ suc n → chosen y x ≡ []
    by zero    x l = dropped x (fails 0 x l)
    by (suc y) x l = trans (dropped x (fails (suc y) x l)) (by y (suc (suc x)) (≤-trans y (suc y) (suc n) (≤-suc y y (≤-refl y)) l))

  one-less : (x y : Nat) → worth x (suc y) ≡ worth (suc (suc x)) y
  one-less x y = arrange (1 ∷ x ∷ y ∷ []) (# 0 ⊕ # 2 ⊕ (# 0 ⊕ (# 0 ⊕ # 2)) ⊕ # 1) (# 2 ⊕ (# 0 ⊕ # 2) ⊕ (# 0 ⊕ (# 0 ⊕ # 1))) refl

  private
    step : (t f n : Nat) → answers (expected t b (suc n) (suc f)) ≡ (ones-for t f b (suc n) ++ answers (expected t b n f))
    step t f n = joined (walk f b λ x _ → only-if t (worth x (suc n)) (single (x , suc n))) (expected t b n f)

  -- From a number of twos that leaves x ones for the target, the walk is `chosen`. What is
  -- left of the fuel is what the twos above n haven't used.
  walked : (n f x : Nat) → f + c ≡ m + n → answers (expected (worth x n) b n f) ≡ chosen n x
  walked zero    f x e = trans (one-found f b x 0) (cong (λ q → only (x ≤ᵇ b) q (x , 0) []) (shifted c (b + sign x) (f + x) ((b + c) + (sign x + 0)) (m + (x + 0))
    (trans (arrange (c ∷ b ∷ sign x ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ # 0 ⊕ # 2) refl) (cong ((b + c) +_) (sym (+-zero (sign x)))))
    (trans (arrange (c ∷ f ∷ x ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ # 0 ⊕ # 2) refl) (trans (cong (_+ x) e) (trans (cong (_+ x) (+-zero m)) (cong (m +_) (sym (+-zero x))))))))
  walked (suc n) zero    x e = sym (starved n (suc n) x e (≤-refl n))
  walked (suc n) (suc f) x e = trans (step (worth x (suc n)) f n)
    (trans (cong (_++ answers (expected (worth x (suc n)) b n f)) (trans (one-found f b x (suc n)) (cong (λ q → only (x ≤ᵇ b) q (x , suc n) []) (shifted (suc c) (b + sign x) (f + x) ((b + c) + (sign x + 1)) (m + (x + suc n))
      (arrange (1 ∷ c ∷ b ∷ sign x ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ # 3)) (# 2 ⊕ # 1 ⊕ (# 3 ⊕ # 0)) refl)
      (trans (arrange (1 ∷ c ∷ f ∷ x ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ # 3)) (# 0 ⊕ # 2 ⊕ # 1 ⊕ # 3) refl)
        (trans (cong (_+ x) e) (arrange (m ∷ suc n ∷ x ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl)))))))
    (trans (cong (only (x ≤ᵇ b) (paid-for b c m (suc n) x) (x , suc n) [] ++_)
        (trans (cong (λ t → answers (expected t b n f)) (one-less x n)) (walked n f (suc (suc x)) (+-cancel 1 (trans e (+-suc m n))))))
      (then-more (x ≤ᵇ b) (paid-for b c m (suc n) x) (x , suc n) _)))

  -- Above y the twos and the fee are more than the target. So the walk begins to count at y.
  walked-to : (k y f x : Nat) → suc (worth x y) ≤ suc y + suc (suc y) → f + c ≡ m + (k + y) → answers (expected (worth x y) b (k + y) f) ≡ chosen y x
  walked-to zero    y f       x l e = walked y f x e
  walked-to (suc k) y zero    x l e = sym (starved (k + y) y x e (≤-trans y (k + y) (suc (k + y)) (more k y) (≤-suc (k + y) (k + y) (≤-refl (k + y)))))
  walked-to (suc k) y (suc f) x l e = trans (step (worth x y) f (k + y))
    (trans (cong (_++ answers (expected (worth x y) b (k + y) f)) (none-found (worth x y) f b (suc (k + y))
      (≤-trans (suc (worth x y)) (suc y + suc (suc y)) (suc (k + y) + suc (suc (k + y))) l (+-mono (suc y) (suc (k + y)) (suc (suc y)) (suc (suc (k + y))) (more k y) (more k y)))))
      (walked-to k y f x l (+-cancel 1 (trans e (+-suc m (k + y))))))

  -- If the target is 0 there is nothing at all.
  nothing-for-0 : (n f : Nat) → answers (expected 0 b n f) ≡ []
  nothing-for-0 zero    f       = none-found 0 f b 0 tt
  nothing-for-0 (suc n) zero    = refl
  nothing-for-0 (suc n) (suc f) = trans (step 0 f n) (trans (cong (_++ answers (expected 0 b n f)) (none-found 0 f b (suc n) tt)) (nothing-for-0 n f))

------------------------------------------------------------------------
-- The arithmetic list

  -- What is paid for with some twos is paid for with one two less, which is two ones more.
  still-paid : (y x : Nat) → paid-for b c m (suc y) x ≡ true → paid-for b c m y (suc (suc x)) ≡ true
  still-paid y x h = test-true ((b + c) + (1 + sign y)) (m + (suc (suc x) + y)) (≤-trans ((b + c) + (1 + sign y)) ((b + c) + (sign x + 1) + 1) (m + (suc (suc x) + y))
      (subst ((b + c) + (1 + sign y) ≤_) (arrange (b + c ∷ 1 ∷ sign x ∷ []) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 1))) (# 0 ⊕ (# 2 ⊕ # 1) ⊕ # 1) refl)
        (+-mono (b + c) (b + c) (1 + sign y) (1 + (sign x + 1)) (≤-refl (b + c)) (≤-trans (sign y) 1 (sign x + 1) (sign≤1 y) (more (sign x) 1))))
      (subst ((b + c) + (sign x + 1) + 1 ≤_) (arrange (m ∷ x ∷ 1 ∷ y ∷ []) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3)) ⊕ # 2) (# 0 ⊕ (# 2 ⊕ (# 2 ⊕ # 1) ⊕ # 3)) refl)
        (+-mono ((b + c) + (sign x + 1)) (m + (x + suc y)) 1 1 (holds ((b + c) + (sign x + 1)) (m + (x + suc y)) h) tt)))
    where
    holds : (k l : Nat) → (k ≤ᵇ l) ≡ true → k ≤ l
    holds k l h = subst (Means k l) h (tested k l)

  going-chosen : (y x : Nat) → paid-for b c m y x ≡ true → going b y x ≡ chosen y x
  going-chosen y x h = by y x h (x ≤ᵇ b) (tested x b) refl
    where
    by : (y x : Nat) → paid-for b c m y x ≡ true → (d : Bool) → Means x b d → d ≡ (x ≤ᵇ b) → goes b d y x ≡ chosen y x
    by y       x h false l e = sym (too-many y x l)
    by zero    x h true  l e = sym (both-hold (sym e) h)
    by (suc y) x h true  l e = trans (cong ((x , suc y) ∷_) (by y (suc (suc x)) (still-paid y x h) (suc (suc x) ≤ᵇ b) (tested (suc (suc x)) b) refl)) (sym (both-hold (sym e) h))

  from-chosen : (y x : Nat) → from-paid b c m y x ≡ chosen y x
  from-chosen y x = by y x (paid-for b c m y x) refl
    where
    by : (y x : Nat) (d : Bool) → paid-for b c m y x ≡ d → tries b c m d y x ≡ chosen y x
    by y       x true  h = going-chosen y x h
    by zero    x false h = sym (dropped x λ _ → h)
    by (suc y) x false h = trans (by y (suc (suc x)) (paid-for b c m y (suc (suc x))) refl) (sym (dropped x λ _ → h))

  -- The start may be lowered to a number d, if above d the fuel can't pay.
  lowered : (r k d x x′ : Nat) → (m + r) - (b + c) ≤ d → (k + d) * 2 + x ≡ r → d * 2 + x′ ≡ r → chosen (k + d) x ≡ chosen d x′
  lowered r zero    d x x′ l e e′ = cong (chosen d) (+-cancel (d * 2) (trans e (sym e′)))
  lowered r (suc k) d x x′ l e e′ = trans (dropped x λ _ → test-false ((b + c) + (sign x + 1)) (m + (x + suc y)) short)
    (lowered r k d (suc (suc x)) x′ l (trans (arrange ((k + d) * 2 ∷ 1 ∷ x ∷ []) (# 0 ⊕ (# 1 ⊕ (# 1 ⊕ # 2))) (# 1 ⊕ (# 1 ⊕ # 0) ⊕ # 2) refl) e) e′)
    where
    y = k + d
    -- (m + r) ≤ (b + c) + d, and r is x and twice y + 1.
    above : m + r ≤ (b + c) + y
    above = difference-covers (m + r) (b + c) y (≤-trans ((m + r) - (b + c)) d y l (more k d))
    twos : m + (suc y * 2 + x) ≡ y + suc (m + (x + suc y))
    twos = trans (cong (λ z → m + (suc (suc z) + x)) (twice y))
      (arrange (m ∷ 1 ∷ y ∷ x ∷ []) (# 0 ⊕ (# 1 ⊕ (# 1 ⊕ (# 2 ⊕ # 2)) ⊕ # 3)) (# 2 ⊕ (# 1 ⊕ (# 0 ⊕ (# 3 ⊕ (# 1 ⊕ # 2))))) refl)
    short : suc (m + (x + suc y)) ≤ (b + c) + (sign x + 1)
    short = ≤-trans (suc (m + (x + suc y))) (b + c) ((b + c) + (sign x + 1))
      (≤-cancel y (suc (m + (x + suc y))) (b + c) (subst (_≤ y + (b + c)) (trans (cong (m +_) (sym e)) twos) (subst (m + r ≤_) (+-comm (b + c) y) above)))
      (subst ((b + c) ≤_) (+-comm (sign x + 1) (b + c)) (more (sign x + 1) (b + c)))

------------------------------------------------------------------------
-- The start

private
  -- The smaller of two numbers is the first one, or it is the second.
  one-of : (m n : Nat) → (smaller m n ≡ m) ⊎ (smaller m n ≡ n)
  one-of m n = by (m ≤ᵇ n)
    where
    by : (d : Bool) → (choose d m n ≡ m) ⊎ (choose d m n ≡ n)
    by true  = inl refl
    by false = inr refl

  fits : (m n : Nat) → (smaller m n ≤ m) × (smaller m n ≤ n)
  fits m n = smaller-fits m n (smaller m n) (≤-refl (smaller m n))

  whole-r : (r y : Nat) → y * 2 ≤ r → y * 2 + (r - y * 2) ≡ r
  whole-r r y l = restores r (y * 2) l

  makes : (r y : Nat) → y * 2 ≤ r → worth (r - y * 2) y ≡ suc r
  makes r y l = trans (arrange (1 ∷ y ∷ r - y * 2 ∷ []) (# 1 ⊕ (# 0 ⊕ # 1) ⊕ # 2) (# 0 ⊕ (# 1 ⊕ # 1 ⊕ # 2)) refl)
    (cong suc (trans (cong (_+ (r - y * 2)) (sym (twice y))) (whole-r r y l)))

-- For every target, both bounds and every fuel: the arithmetic list is the one that CA21O's
-- formula walks to, payment by payment.
in-order : (t b c m : Nat) → payments t b c m ≡ answers (expected t b c m)
in-order zero    b c m = sym (nothing-for-0 b c m c m)
in-order (suc r) b c m = trans (from-chosen b c m low (r - low * 2)) (trans (sym (down (one-of high d))) (sym up))
  where
  high = smaller c (quotient r 1)
  d    = (m + r) - (b + c)
  low  = smaller high d
  high≤ : high * 2 ≤ r
  high≤ = quotient-fits r 1 high (snd (fits c (quotient r 1)))
  low≤ : low * 2 ≤ r
  low≤ = quotient-fits r 1 low (≤-trans low high (quotient r 1) (fst (fits high d)) (snd (fits c (quotient r 1))))

  -- From the most twos that fit down to those that the fuel could pay for
  down : (low ≡ high) ⊎ (low ≡ d) → chosen b c m high (r - high * 2) ≡ chosen b c m low (r - low * 2)
  down (inl e) = cong (λ y → chosen b c m y (r - y * 2)) (sym e)
  down (inr e) = by (rest low high (fst (fits high d)))
    where
    by : (Σ Nat λ k → low + k ≡ high) → chosen b c m high (r - high * 2) ≡ chosen b c m low (r - low * 2)
    by (k , f) = trans (cong (λ y → chosen b c m y (r - high * 2)) (sym here))
      (lowered b c m r k low (r - high * 2) (r - low * 2) (subst (d ≤_) (sym e) (≤-refl d)) (trans (cong (λ y → y * 2 + (r - high * 2)) here) (whole-r r high high≤)) (whole-r r low low≤))
      where
      here : k + low ≡ high
      here = trans (+-comm k low) f

  -- From all the twos down to the most that fit
  up : answers (expected (suc r) b c m) ≡ chosen b c m high (r - high * 2)
  up = trans (cong (λ t → answers (expected t b c m)) (sym (makes r high high≤))) (by (one-of c (quotient r 1)))
    where
    x = r - high * 2
    by : (high ≡ c) ⊎ (high ≡ quotient r 1) → answers (expected (worth x high) b c m) ≡ chosen b c m high x
    by (inl e) = trans (cong (λ n → answers (expected (worth x high) b n m)) (sym e)) (walked b c m high m x (cong (m +_) (sym e)))
    by (inr e) = begin (rest high c (fst (fits c (quotient r 1))))
      where
      above : suc (worth x high) ≤ suc high + suc (suc high)
      above = subst (_≤ suc high + suc (suc high)) (cong suc (sym (makes r high high≤))) (beyond (r ≤ᵇ (high + suc high)) (tested r (high + suc high)))
        where
        beyond : (q : Bool) → Means r (high + suc high) q → suc (suc r) ≤ suc high + suc (suc high)
        beyond true  l = subst (suc r ≤_) (sym (+-suc high (suc high))) l
        beyond false l = ⊥-elim (never high (subst (suc high ≤_) (sym e) (quotient-greatest r 1 (suc high)
          (subst (_≤ r) (trans (arrange (1 ∷ high ∷ []) (# 0 ⊕ (# 1 ⊕ (# 0 ⊕ # 1))) (# 0 ⊕ (# 0 ⊕ (# 1 ⊕ # 1))) refl) (cong (λ z → suc (suc z)) (sym (twice high)))) l))))
      begin : (Σ Nat λ k → high + k ≡ c) → answers (expected (worth x high) b c m) ≡ chosen b c m high x
      begin (k , f) = trans (cong (λ n → answers (expected (worth x high) b n m)) (sym here)) (walked-to b c m k high m x above (cong (m +_) (sym here)))
        where
        here : k + high ≡ c
        here = trans (+-comm k high) f
