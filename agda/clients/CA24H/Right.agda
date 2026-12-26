{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H: the arithmetic is the generated search of CA23N, for every target, both
-- bounds and every fuel. The list and the status are proved apart.
module CA24H.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign)
open import CA19H.Rule using (rule)
open import CA23N.Query using (result)
open import CA23N.Closed using (closed)
open import CA23N.Line using (Cell; line)
open import CA23N.Order using (also; kept-if; paid-for; cell; in-order)
open import CA23N.Right using (status-is)
open import CA24H.Even

private
  only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  only-one zero    zero    p q = refl
  only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

  smaller-left : (m n : Nat) → m ≤ n → smaller m n ≡ m
  smaller-left m n l = cong (λ d → choose d m n) (test-true m n l)

  smaller-right : (m n : Nat) → suc n ≤ m → smaller m n ≡ n
  smaller-right m n l = cong (λ d → choose d m n) (test-false m n l)

  before : (n : Nat) {k : Nat} → suc n ≤ k → n ≤ k
  before n {k} = ≤-trans n (suc n) k (≤-suc n n (≤-refl n))

  also-true : (p : Bool) → also p true ≡ p
  also-true true  = refl
  also-true false = refl

  also-false : (p : Bool) → also p false ≡ false
  also-false true  = refl
  also-false false = refl

  -- Only the cells of the line itself matter.
  same-line : (g h : Cell) (t : Nat) → ((x y : Nat) → x + y ≡ t → g x y ≡ h x y) → (n y : Nat) → n + y ≡ t → line g n y ≡ line h n y
  same-line g h t e zero    y k = e 0 y k
  same-line g h t e (suc n) y k = trans (cong (_++ line g n (suc y)) (e (suc n) y k)) (cong (h (suc n) y ++_) (same-line g h t e n (suc y) (trans (+-suc n y) k)))

  empty-line : (n y : Nat) → line (λ _ _ → []) n y ≡ []
  empty-line zero    y = refl
  empty-line (suc n) y = empty-line n (suc y)

  boxed : (b c : Nat) → Cell
  boxed b c x y = kept-if (also (x ≤ᵇ b) (y ≤ᵇ c)) (x , y)

  with-price : (b c m x y : Nat) (d : Bool) → paid-for b c m x y ≡ d → cell b c m x y ≡ kept-if (also (x ≤ᵇ b) (also (y ≤ᵇ c) d)) (x , y)
  with-price b c m x y d e = cong (λ r → kept-if (also (x ≤ᵇ b) (also (y ≤ᵇ c) r)) (x , y)) e

------------------------------------------------------------------------
-- The whole line, cut by the bounds

private
  -- From an x within its bound down
  under : (b c n y : Nat) → n ≤ b → line (boxed b c) n y ≡ choose (y ≤ᵇ c) (down (smaller n (c - y)) n y) []
  under b c zero    y l = by (y ≤ᵇ c)
    where
    by : (d : Bool) → kept-if d (0 , y) ≡ choose d (down (smaller 0 (c - y)) 0 y) []
    by true  = refl
    by false = refl
  under b c (suc n) y l = trans (cong (λ d → kept-if (also d (y ≤ᵇ c)) (suc n , y) ++ line (boxed b c) n (suc y)) (test-true (suc n) b l))
    (trans (cong (kept-if (y ≤ᵇ c) (suc n , y) ++_) (under b c n (suc y) (before n l))) (by (y ≤ᵇ c) (tested y c)))
    where
    next : List (Nat × Nat)
    next = choose (suc y ≤ᵇ c) (down (smaller n (c - suc y)) n (suc y)) []
    drop-one : (c y : Nat) → suc y ≤ c → c - y ≡ suc (c - suc y)
    drop-one (suc c) zero    l = refl
    drop-one (suc c) (suc y) l = drop-one c y l
    by : (d : Bool) → Means y c d → kept-if d (suc n , y) ++ next ≡ choose d (down (smaller (suc n) (c - y)) (suc n) y) []
    by false k = cong (λ d → choose d (down (smaller n (c - suc y)) n (suc y)) []) (test-false (suc y) c (≤-suc (suc c) y k))
    by true  k = pick (splits y c k)
      where
      pick : (y ≡ c) ⊎ (suc y ≤ c) → (suc n , y) ∷ next ≡ down (smaller (suc n) (c - y)) (suc n) y
      pick (inl e) = trans (cong (λ d → (suc n , y) ∷ choose d (down (smaller n (c - suc y)) n (suc y)) []) (test-false (suc y) c (reflexive (cong suc (sym e)))))
        (cong (λ k → down (smaller (suc n) k) (suc n) y) (sym (nothing-left c y (reflexive (sym e)))))
      pick (inr q) = trans (cong (λ d → (suc n , y) ∷ choose d (down (smaller n (c - suc y)) n (suc y)) []) (test-true (suc y) c q))
        (cong (λ k → down k (suc n) y) (sym (trans (cong (smaller (suc n)) (drop-one c y q)) (one-more n (c - suc y)))))
        where
        one-more : (m n : Nat) → smaller (suc m) (suc n) ≡ suc (smaller m n)
        one-more m n = two (m ≤ᵇ n)
          where
          two : (d : Bool) → choose d (suc m) (suc n) ≡ suc (choose d m n)
          two true  = refl
          two false = refl

  -- Above the bound of x there is nothing.
  above : (b c k y : Nat) → line (boxed b c) (k + b) y ≡ line (boxed b c) b (k + y)
  above b c zero    y = refl
  above b c (suc k) y = trans (cong (λ d → kept-if (also d (y ≤ᵇ c)) (suc (k + b) , y) ++ line (boxed b c) (k + b) (suc y)) (test-false (suc (k + b)) b (more k b)))
    (trans (above b c k (suc y)) (cong (line (boxed b c) b) (+-suc k y)))

  whole-line : (t b c : Nat) → line (boxed b c) t 0 ≡ pairs t b c
  whole-line t b c = by (t ≤ᵇ b) (tested t b)
    where
    from-top : Nat → List (Nat × Nat)
    from-top x = choose ((t - x) ≤ᵇ c) (down (smaller x (c - (t - x))) x (t - x)) []
    by : (d : Bool) → Means t b d → line (boxed b c) t 0 ≡ pairs t b c
    by true  l = trans (under b c t 0 l) (trans (cong (λ y → choose (y ≤ᵇ c) (down (smaller t (c - y)) t y) []) (sym (nothing-left t t (≤-refl t))))
      (cong from-top (sym (smaller-left t b l))))
    by false l = trans (cong (λ n → line (boxed b c) n 0) (sym together)) (trans (above b c (t - b) 0) (trans (cong (line (boxed b c) b) (+-zero (t - b)))
      (trans (under b c b (t - b) (≤-refl b)) (cong from-top (sym (smaller-right t b l))))))
      where
      together : (t - b) + b ≡ t
      together = trans (+-comm (t - b) b) (restores t b (before b l))

------------------------------------------------------------------------
-- The three cases

private
  -- What a pair of the line costs is the bounds and one unit for each number that isn't 0.
  price-true : (b c m x y t : Nat) → x + y ≡ t → (b + c) + (sign x + sign y) ≤ m + t → paid-for b c m x y ≡ true
  price-true b c m x y t e l = test-true ((b + c) + (sign x + sign y)) (m + (x + y)) (subst (λ n → (b + c) + (sign x + sign y) ≤ m + n) (sym e) l)

  price-false : (b c m x y t : Nat) → x + y ≡ t → suc (m + t) ≤ (b + c) + (sign x + sign y) → paid-for b c m x y ≡ false
  price-false b c m x y t e l = test-false ((b + c) + (sign x + sign y)) (m + (x + y)) (subst (λ n → suc (m + n) ≤ (b + c) + (sign x + sign y)) (sym e) l)

  signs : (x y : Nat) → sign x + sign y ≤ 2
  signs zero    zero    = tt
  signs zero    (suc y) = tt
  signs (suc x) zero    = tt
  signs (suc x) (suc y) = tt

  two-more : (n s : Nat) → s ≤ 2 → n + s ≤ suc (suc n)
  two-more n s l = subst (n + s ≤_) (+-comm n 2) (+-mono n n s 2 (≤-refl n) l)

  -- On a line above 0, one number at least isn't 0.
  not-both : (x y r : Nat) → x + y ≡ suc r → 1 ≤ sign x + sign y
  not-both zero    (suc y) r e = tt
  not-both (suc x) y       r e = tt

  all-paid : (t b c m : Nat) → ((x y : Nat) → x + y ≡ t → (b + c) + (sign x + sign y) ≤ m + t) → line (cell b c m) t 0 ≡ pairs t b c
  all-paid t b c m h = trans (same-line (cell b c m) (boxed b c) t (λ x y e → trans (with-price b c m x y true (price-true b c m x y t e (h x y e)))
    (cong (λ q → kept-if (also (x ≤ᵇ b) q) (x , y)) (also-true (y ≤ᵇ c)))) t 0 (+-zero t)) (whole-line t b c)

  no-cell : (b c m x y : Nat) → paid-for b c m x y ≡ false → cell b c m x y ≡ []
  no-cell b c m x y e = trans (with-price b c m x y false e)
    (cong (λ q → kept-if q (x , y)) (trans (cong (also (x ≤ᵇ b)) (also-false (y ≤ᵇ c))) (also-false (x ≤ᵇ b))))

  none-paid : (t b c m : Nat) → ((x y : Nat) → x + y ≡ t → suc (m + t) ≤ (b + c) + (sign x + sign y)) → line (cell b c m) t 0 ≡ []
  none-paid t b c m h = trans (same-line (cell b c m) (λ _ _ → []) t (λ x y e → no-cell b c m x y (price-false b c m x y t e (h x y e))) t 0 (+-zero t)) (empty-line t 0)

  -- With one unit missing for the pairs inside, only the two at the ends are left.
  ends-paid : (r b c m : Nat) → suc (b + c) ≡ m + suc r → line (cell b c m) (suc r) 0 ≡ zeros (suc r) b c
  ends-paid r b c m e = trans (cong (_++ line (cell b c m) r 1) at-left) (cong (choose (suc r ≤ᵇ b) ((suc r , 0) ∷ []) [] ++_) (inside r 0 (+-comm r 1)))
    where
    kept : (d : Bool) (v : Nat × Nat) → kept-if (also d true) v ≡ choose d (v ∷ []) []
    kept true  v = refl
    kept false v = refl
    enough : (b + c) + 1 ≤ m + suc r
    enough = subst ((b + c) + 1 ≤_) (trans (+-comm (b + c) 1) e) (≤-refl ((b + c) + 1))
    missing : suc (m + suc r) ≤ (b + c) + 2
    missing = reflexive (trans (cong suc (sym e)) (+-comm 2 (b + c)))
    at-left : cell b c m (suc r) 0 ≡ choose (suc r ≤ᵇ b) ((suc r , 0) ∷ []) []
    at-left = trans (with-price b c m (suc r) 0 true (price-true b c m (suc r) 0 (suc r) (+-zero (suc r)) enough)) (kept (suc r ≤ᵇ b) (suc r , 0))
    inside : (n y : Nat) → n + suc y ≡ suc r → line (cell b c m) n (suc y) ≡ choose (suc r ≤ᵇ c) ((0 , suc r) ∷ []) []
    inside zero    y k = trans (with-price b c m 0 (suc y) true (price-true b c m 0 (suc y) (suc r) k enough))
      (subst (λ z → kept-if (also (z ≤ᵇ c) true) (0 , z) ≡ choose (suc r ≤ᵇ c) ((0 , suc r) ∷ []) []) (sym k) (kept (suc r ≤ᵇ c) (0 , suc r)))
    inside (suc n) y k = trans (cong (_++ line (cell b c m) n (suc (suc y))) (no-cell b c m (suc n) (suc y) (price-false b c m (suc n) (suc y) (suc r) k missing)))
      (inside n (suc y) (trans (+-suc n (suc y)) k))

-- The list, for every fuel
list-right : (t b c m : Nat) → line (cell b c m) t 0 ≡ listed (paid t b c m) t b c
list-right zero b c m = by ((b + c) ≤ᵇ m) (tested (b + c) m)
  where
  zero-cost : (x y : Nat) → x + y ≡ 0 → (b + c) + (sign x + sign y) ≡ b + c
  zero-cost zero zero e = +-zero (b + c)
  by : (d : Bool) → Means (b + c) m d → line (cell b c m) 0 0 ≡ listed (choose d whole none) 0 b c
  by true  l = all-paid 0 b c m λ x y e → subst (_≤ m + 0) (sym (zero-cost x y e)) (subst (b + c ≤_) (sym (+-zero m)) l)
  by false l = none-paid 0 b c m λ x y e → subst (suc (m + 0) ≤_) (sym (zero-cost x y e)) (subst (λ n → suc n ≤ b + c) (sym (+-zero m)) l)
list-right (suc r) b c m = by (suc (suc (b + c)) ≤ᵇ (m + suc r)) (tested (suc (suc (b + c))) (m + suc r))
  where
  t = suc r
  by : (d : Bool) → Means (suc (suc (b + c))) (m + t) d → line (cell b c m) t 0 ≡ listed (choose d whole (choose (suc (b + c) ≤ᵇ (m + t)) ends none)) t b c
  by true  l = all-paid t b c m λ x y e → ≤-trans ((b + c) + (sign x + sign y)) (suc (suc (b + c))) (m + t) (two-more (b + c) (sign x + sign y) (signs x y)) l
  by false l = next (suc (b + c) ≤ᵇ (m + t)) (tested (suc (b + c)) (m + t))
    where
    next : (d : Bool) → Means (suc (b + c)) (m + t) d → line (cell b c m) t 0 ≡ listed (choose d ends none) t b c
    next true  k = ends-paid r b c m (only-one (suc (b + c)) (m + t) k l)
    next false k = none-paid t b c m λ x y e → ≤-trans (suc (m + t)) (suc (b + c)) ((b + c) + (sign x + sign y)) k
      (subst (_≤ (b + c) + (sign x + sign y)) (+-comm (b + c) 1) (+-mono (b + c) (b + c) 1 (sign x + sign y) (≤-refl (b + c)) (not-both x y r e)))

answers-right : (t b c m : Nat) → answers (result t b c m) ≡ listed (paid t b c m) t b c
answers-right t b c m = trans (cong answers (closed t b c m)) (trans (in-order t b c m) (list-right t b c m))

-- The status is CA20M's rule and asks for no pair.
status-right : (t b c m : Nat) → status (result t b c m) ≡ rule b c m
status-right = status-is

direct-right : (t b c m : Nat) → result t b c m ≡ direct t b c m
direct-right t b c m = both-parts (result t b c m) (answers-right t b c m) (status-right t b c m)
  where
  both-parts : (o : Outcome (Nat × Nat)) {vs : List (Nat × Nat)} {s : Status} → answers o ≡ vs → status o ≡ s → o ≡ outcome vs s
  both-parts (outcome _ _) refl refl = refl

------------------------------------------------------------------------
-- The only fuel that can give a proper part of the answers, for a target above 0

module _ (r b c m : Nat) where
  private t = suc r

  -- At b + c + 1 - t the pairs with a 0,
  at-one-fuel : m + t ≡ suc (b + c) → answers (result t b c m) ≡ zeros t b c
  at-one-fuel e = trans (answers-right t b c m) (cong (λ p → listed p t b c) (trans
    (cong (λ d → choose d whole (choose (suc (b + c) ≤ᵇ (m + t)) ends none)) (test-false (suc (suc (b + c))) (m + t) (reflexive (cong suc e))))
    (cong (λ d → choose d ends none) (test-true (suc (b + c)) (m + t) (reflexive (sym e))))))

  -- with more all of them,
  above-it : suc (suc (b + c)) ≤ m + t → answers (result t b c m) ≡ pairs t b c
  above-it l = trans (answers-right t b c m) (cong (λ d → listed (choose d whole (choose (suc (b + c) ≤ᵇ (m + t)) ends none)) t b c) (test-true (suc (suc (b + c))) (m + t) l))

  -- and with less none.
  below-it : m + t ≤ b + c → answers (result t b c m) ≡ []
  below-it l = trans (answers-right t b c m) (cong (λ p → listed p t b c) (trans
    (cong (λ d → choose d whole (choose (suc (b + c) ≤ᵇ (m + t)) ends none)) (test-false (suc (suc (b + c))) (m + t) (≤-suc (suc (m + t)) (suc (b + c)) l)))
    (cong (λ d → choose d ends none) (test-false (suc (b + c)) (m + t) l))))

------------------------------------------------------------------------
-- The reader of the first and the last answer

private
  last-down : (n x y : Nat) (v : Nat × Nat) → last-of v (down n x y) ≡ (x - n , n + y)
  last-down zero    x y v = refl
  last-down (suc n) x y v = trans (last-down n (x - 1) (suc y) (x , y)) (pair≡ (one-by-one x n) (+-suc n y))
    where
    pair≡ : {a b c d : Nat} → a ≡ b → c ≡ d → (a , c) ≡ (b , d)
    pair≡ {a} {b} {c} e f = trans (cong (_, c) e) (cong (b ,_) f)
    one-by-one : (x n : Nat) → (x - 1) - n ≡ x - suc n
    one-by-one zero    zero    = refl
    one-by-one zero    (suc n) = refl
    one-by-one (suc x) n       = refl

  down-outer : (n x y : Nat) → outer (down n x y) ≡ first-last n x y
  down-outer zero    x y = refl
  down-outer (suc n) x y = trans (shape n (x - 1) (suc y)) (cong (λ v → (x , y) ∷ v ∷ []) (last-down (suc n) x y (x , y)))
    where
    shape : (k u v : Nat) → outer ((x , y) ∷ down k u v) ≡ (x , y) ∷ last-of (x , y) (down k u v) ∷ []
    shape zero    u v = refl
    shape (suc k) u v = refl

  zeros-outer : (t b c : Nat) → outer (zeros t b c) ≡ zeros t b c
  zeros-outer t b c = by (t ≤ᵇ b) (t ≤ᵇ c)
    where
    by : (d e : Bool) → outer (choose d ((t , 0) ∷ []) [] ++ choose e ((0 , t) ∷ []) []) ≡ choose d ((t , 0) ∷ []) [] ++ choose e ((0 , t) ∷ []) []
    by true  true  = refl
    by true  false = refl
    by false true  = refl
    by false false = refl

  outer-listed : (p : Paid) (t b c : Nat) → outer (listed p t b c) ≡ outer-of p t b c
  outer-listed none  t b c = refl
  outer-listed ends  t b c = zeros-outer t b c
  outer-listed whole t b c = by ((t - top t b) ≤ᵇ c)
    where
    by : (d : Bool) → outer (choose d (down (more-pairs t b c) (top t b) (t - top t b)) []) ≡ choose d (first-last (more-pairs t b c) (top t b) (t - top t b)) []
    by true  = down-outer (more-pairs t b c) (top t b) (t - top t b)
    by false = refl

-- For every fuel it is what is first and last in the search, not only where nothing lies between.
outer-right : (t b c m : Nat) → outer-pairs t b c m ≡ outer (answers (result t b c m))
outer-right t b c m = sym (trans (cong outer (answers-right t b c m)) (outer-listed (paid t b c m) t b c))
