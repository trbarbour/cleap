{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14D, the theorem: the expansion of the answer is what the two draws return, in their
-- order, at every fuel. The status has a rule of its own.
module CA14D.Agreement where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; _≟_; yes; no)
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; answers; status; both; join; Exhausted; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA10F.Closed using (walk)
open import CA12D.Numbers
open import CA12D.Replay using (select; positive; finished)
open import CA14D.Model
open import CA14D.Solver

------------------------------------------------------------------------
-- What the reference returns: the solutions that the fuel pays for

-- With the sum in place of t, and so without a difference.
Paid : (b c fuel x y : Nat) → Set
Paid b c fuel x y = (b + c) + (positive x + positive y) ≤ (x + y) + fuel

Returned : (t b c fuel : Nat) → Payment → Set
Returned t b c fuel (x , y) = (x ≤ b) × (y ≤ c) × (x + y ≡ t) × Paid b c fuel x y

private
  test-to : (t x y : Nat) (v : Payment) → v ∈ answers (test t x y) → (x + y ≡ t) × ((x , y) ≡ v)
  test-to t x y v m with (x + y) ≟ t
  ... | yes e = e , only (subst (λ d → v ∈ answers (select d (x , y))) (==-same (x + y) t e) m)
    where
    only : v ∈ ((x , y) ∷ []) → (x , y) ≡ v
    only (inl e) = e
    only (inr ())
  ... | no n = ⊥-elim (subst (λ d → v ∈ answers (select d (x , y))) (==-other (x + y) t n) m)

  test-from : (t x y : Nat) → x + y ≡ t → (x , y) ∈ answers (test t x y)
  test-from t x y e = subst (λ d → (x , y) ∈ answers (select d (x , y))) (sym (==-same (x + y) t e)) (inl refl)

  Second : (t c x fuel : Nat) → Payment → Set
  Second t c x fuel v = Σ Nat λ y → (y ≤ c) × (x + y ≡ t) × ((x , y) ≡ v) × (c + positive y ≤ y + fuel)

  second-to : (t c x f : Nat) (v : Payment) → v ∈ answers (second t c x f) → Second t c x f v
  second-to t zero    x f       v m = let e , i = test-to t x 0 v m in 0 , tt , e , i , tt
  second-to t (suc c) x zero    v ()
  second-to t (suc c) x (suc f) v m = by (∈-++⁻ (answers (test t x (suc c))) m)
    where
    by : (v ∈ answers (test t x (suc c))) ⊎ (v ∈ answers (second t c x f)) → Second t (suc c) x (suc f) v
    by (inl i) = let e , j = test-to t x (suc c) v i in suc c , ≤-refl c , e , j , +-mono c c 1 (suc f) (≤-refl c) tt
    by (inr i) = let y , p , e , j , q = second-to t c x f v i in
      y , ≤-suc y c p , e , j , subst (suc (c + positive y) ≤_) (sym (+-suc y f)) q

  second-from : (t c x f y : Nat) → y ≤ c → x + y ≡ t → c + positive y ≤ y + f → (x , y) ∈ answers (second t c x f)
  second-from t zero    x f       zero    p e q = test-from t x 0 e
  second-from t zero    x f       (suc y) () e q
  second-from t (suc c) x zero    zero    p e ()
  second-from t (suc c) x zero    (suc y) p e q = ⊥-elim (not-above c (≤-trans (suc c) y c
    (subst (suc c ≤_) (+-zero y) (subst (_≤ y + 0) (+-comm c 1) q)) p))
  second-from t (suc c) x (suc f) y       p e q with y ≟ suc c
  ... | yes i = ∈-++ˡ (answers (test t x (suc c))) (subst (λ z → (x , y) ∈ answers (test t x z)) i (test-from t x y e))
  ... | no n  = ∈-++ʳ (answers (test t x (suc c))) (second-from t c x f y (strict y (suc c) p n) e (subst (suc (c + positive y) ≤_) (+-suc y f) q))

  shift : (b m n : Nat) → (suc b + m) + suc n ≡ suc (suc b) + (m + n)
  shift b m n = trans (+-suc (suc b + m) n) (cong suc (+-assoc (suc b) m n))

  cancel : (k m n : Nat) → k + m ≤ k + n → m ≤ n
  cancel zero    m n p = p
  cancel (suc k) m n p = cancel k m n p

returned-to : (t b c f : Nat) (v : Payment) → v ∈ answers (reference t b c f) → Returned t b c f v
returned-to t zero c f v m =
  let y , p , e , i , q = second-to t c 0 f v m in subst (Returned t 0 c f) i (tt , p , e , q)
returned-to t (suc b) c zero    v ()
returned-to t (suc b) c (suc f) v m = by (∈-++⁻ (answers (second t c (suc b) f)) m)
  where
  later : (v : Payment) → Returned t b c f v → Returned t (suc b) c (suc f) v
  later (x , y) (p , q , e , r) = ≤-suc x b p , q , e , subst (suc ((b + c) + (positive x + positive y)) ≤_) (sym (+-suc (x + y) f)) r
  by : (v ∈ answers (second t c (suc b) f)) ⊎ (v ∈ answers (reference t b c f)) → Returned t (suc b) c (suc f) v
  by (inl i) = let y , p , e , j , q = second-to t c (suc b) f v i in subst (Returned t (suc b) c (suc f)) j (≤-refl b , p , e ,
    subst (_≤ (suc b + y) + suc f) (sym (shift b c (positive y)))
      (subst (suc (suc b) + (c + positive y) ≤_) (sym (shift b y f)) (+-mono (suc (suc b)) (suc (suc b)) (c + positive y) (y + f) (≤-refl b) q)))
  by (inr i) = later v (returned-to t b c f v i)

returned-from : (t b c f : Nat) (v : Payment) → Returned t b c f v → v ∈ answers (reference t b c f)
returned-from t zero    c f       (zero , y) (p , q , e , r) = second-from t c 0 f y q e r
returned-from t zero    c f       (suc x , y) (() , _)
returned-from t (suc b) c zero    (x , y) (p , q , e , r) with x ≟ suc b
... | yes i = ⊥-elim (not-above (suc b + c) (≤-trans (suc (suc b + c)) (suc b + y) (suc b + c)
    (subst (suc (suc b + c) ≤_) (+-zero (suc b + y))
      (≤-trans (suc (suc b + c)) ((suc b + c) + (1 + positive y)) ((suc b + y) + 0)
        (subst (suc (suc b + c) ≤_) (sym (shift b c (positive y))) (+-mono (suc (suc b)) (suc (suc b)) c (c + positive y) (≤-refl b)
          (subst (_≤ c + positive y) (+-zero c) (+-mono c c 0 (positive y) (≤-refl c) tt))))
        (subst (λ x → (suc b + c) + (positive x + positive y) ≤ (x + y) + 0) i r)))
    (+-mono (suc b) (suc b) y c (≤-refl b) q)))
... | no n = ⊥-elim (not-above (b + c) (≤-trans (suc (b + c)) (x + y) (b + c)
    (subst (suc (b + c) ≤_) (+-zero (x + y)) (≤-trans (suc (b + c)) ((suc b + c) + (positive x + positive y)) ((x + y) + 0)
      (subst (_≤ (suc b + c) + (positive x + positive y)) (+-zero (suc b + c)) (+-mono (suc b + c) (suc b + c) 0 (positive x + positive y) (≤-refl (b + c)) tt)) r))
    (+-mono x b y c (strict x (suc b) p n) q)))
returned-from t (suc b) c (suc f) (x , y) (p , q , e , r) with x ≟ suc b
... | yes i = ∈-++ˡ (answers (second t c (suc b) f)) (subst (λ z → (z , y) ∈ answers (second t c (suc b) f)) (sym i)
    (second-from t c (suc b) f y q (subst (λ z → z + y ≡ t) i e)
      (cancel (suc (suc b)) (c + positive y) (y + f) (subst (_≤ suc (suc b) + (y + f)) (shift b c (positive y))
        (subst ((suc b + c) + (1 + positive y) ≤_) (shift b y f) (subst (λ x → (suc b + c) + (positive x + positive y) ≤ (x + y) + suc f) i r))))))
... | no n = ∈-++ʳ (answers (second t c (suc b) f)) (returned-from t b c f (x , y)
    (strict x (suc b) p n , q , e , subst (suc ((b + c) + (positive x + positive y)) ≤_) (+-suc (x + y) f) r))

------------------------------------------------------------------------
-- The order: x falls. Two such lists with the same members are the same list.

Falling : Nat → List Payment → Set
Falling n []       = ⊤
Falling n (v ∷ vs) = (suc (fst v) ≤ n) × Falling (fst v) vs

private
  below : (n : Nat) (vs : List Payment) → Falling n vs → (v : Payment) → v ∈ vs → suc (fst v) ≤ n
  below n (w ∷ vs) (p , _) v (inl e) = subst (λ v → suc (fst v) ≤ n) e p
  below n (w ∷ vs) (p , f) v (inr m) = ≤-trans (suc (fst v)) (fst w) n (below (fst w) vs f v m) (≤-trans (fst w) (suc (fst w)) n (≤-suc (fst w) (fst w) (≤-refl (fst w))) p)

  same-list : (m n : Nat) (vs ws : List Payment) → Falling m vs → Falling n ws
            → ((v : Payment) → v ∈ vs → v ∈ ws) → ((v : Payment) → v ∈ ws → v ∈ vs) → vs ≡ ws
  same-list m n []       []       f g to from = refl
  same-list m n []       (w ∷ ws) f g to from = ⊥-elim (from w (inl refl))
  same-list m n (v ∷ vs) []       f g to from = ⊥-elim (to v (inl refl))
  same-list m n (v ∷ vs) (w ∷ ws) (p , f) (q , g) to from = trans (cong (_∷ vs) heads) (cong (w ∷_) (same-list (fst v) (fst w) vs ws f g
    (λ z i → rest (fst v) w (below (fst v) vs f z i) (cong fst heads) (to z (inr i)))
    (λ z i → rest (fst w) v (below (fst w) ws g z i) (cong fst (sym heads)) (from z (inr i)))))
    where
    rest : {us : List Payment} (k : Nat) (u : Payment) {z : Payment} → suc (fst z) ≤ k → k ≡ fst u → z ∈ (u ∷ us) → z ∈ us
    rest k u {z} l e (inl i) = ⊥-elim (not-above (fst z) (subst (suc (fst z) ≤_) (trans e (cong fst i)) l))
    rest k u     l e (inr i) = i
    heads : v ≡ w
    heads = by (to v (inl refl)) (from w (inl refl))
      where
      by : v ∈ (w ∷ ws) → w ∈ (v ∷ vs) → v ≡ w
      by (inl e) _       = sym e
      by (inr _) (inl e) = e
      by (inr i) (inr j) = ⊥-elim (not-above (fst v) (≤-trans (suc (fst v)) (fst w) (fst v) (below (fst w) ws g v i)
        (≤-trans (fst w) (suc (fst w)) (fst v) (≤-suc (fst w) (fst w) (≤-refl (fst w))) (below (fst v) vs f w j))))

  -- For one x there is one answer at most, and all of them have this x.
  seconds : (t c x f : Nat) (ws : List Payment) → Falling x ws → Falling (suc x) (answers (second t c x f) ++ ws)
  seconds t c x f ws g = alone (answers (second t c x f)) (one-only c f)
    where
    Single : List Payment → Set
    Single []           = ⊤
    Single (v ∷ [])     = fst v ≡ x
    Single (_ ∷ _ ∷ _) = ⊥
    wider : (vs : List Payment) → Falling x vs → Falling (suc x) vs
    wider []       _       = tt
    wider (v ∷ vs) (p , h) = ≤-suc (suc (fst v)) x p , h
    alone : (vs : List Payment) → Single vs → Falling (suc x) (vs ++ ws)
    alone []       _ = wider ws g
    alone (v ∷ []) e = reflexive e , subst (λ n → Falling n ws) (sym e) g
    alone (_ ∷ _ ∷ _) ()
    single-test : (y : Nat) → Single (answers (test t x y))
    single-test y with x + y == t
    ... | true  = refl
    ... | false = tt
    nothing-left : (vs : List Payment) → ((v : Payment) → v ∈ vs → ⊥) → vs ≡ []
    nothing-left []       n = refl
    nothing-left (v ∷ vs) n = ⊥-elim (n v (inl refl))
    no-more : (us vs : List Payment) → vs ≡ [] → Single us → Single (us ++ vs)
    no-more []       vs e s = subst Single (sym e) tt
    no-more (u ∷ []) vs e s = subst (λ vs → Single (u ∷ vs)) (sym e) s
    no-more (_ ∷ _ ∷ _) vs e ()
    one-only : (c f : Nat) → Single (answers (second t c x f))
    one-only zero    f       = single-test 0
    one-only (suc c) zero    = tt
    one-only (suc c) (suc f) with (x + suc c) ≟ t
    ... | yes e = no-more (answers (test t x (suc c))) (answers (second t c x f)) (nothing-left _ λ v i →
          let y , p , e′ , _ = second-to t c x f v i in not-above c (subst (_≤ c) (+-cancel x (trans e′ (sym e))) p)) (single-test (suc c))
    ... | no n = subst (λ d → Single (answers (select d (x , suc c)) ++ answers (second t c x f))) (sym (==-other (x + suc c) t n)) (one-only c f)

  no-end : (xs : List Payment) → (xs ++ []) ≡ xs
  no-end []       = refl
  no-end (x ∷ xs) = cong (x ∷_) (no-end xs)

reference-falls : (t b c f : Nat) → Falling (suc b) (answers (reference t b c f))
reference-falls t zero    c f       = subst (Falling 1) (no-end (answers (second t c 0 f))) (seconds t c 0 f [] tt)
reference-falls t (suc b) c zero    = tt
reference-falls t (suc b) c (suc f) = seconds t c (suc b) f (answers (reference t b c f)) (reference-falls t b c f)

------------------------------------------------------------------------
-- The expansion of an answer, by increasing y

pay : (t y : Nat) → Payment
pay t y = t - y , y

listed : (t first n : Nat) → List Payment
listed t first zero    = []
listed t first (suc n) = pay t first ∷ listed t (suc first) n

expand : Nat → Answer → List Payment
expand t none              = []
expand t (one y)           = pay t y ∷ []
expand t (span first last) = listed t first (count (span first last))
expand t (ends last)       = pay t 0 ∷ pay t last ∷ []

private
  listed-to : (t a n : Nat) (v : Payment) → v ∈ listed t a n → Σ Nat λ y → (a ≤ y) × (suc y ≤ a + n) × (pay t y ≡ v)
  listed-to t a zero    v ()
  listed-to t a (suc n) v (inl e) = a , ≤-refl a , subst (suc a ≤_) (sym (+-suc a n)) (subst (_≤ a + n) (+-zero a) (+-mono a a 0 n (≤-refl a) tt)) , e
  listed-to t a (suc n) v (inr i) = let y , l , u , e = listed-to t (suc a) n v i in
    y , ≤-trans a (suc a) y (≤-suc a a (≤-refl a)) l , subst (suc y ≤_) (sym (+-suc a n)) u , e

  listed-from : (t a n y : Nat) → a ≤ y → suc y ≤ a + n → pay t y ∈ listed t a n
  listed-from t a zero    y l u = ⊥-elim (not-above y (≤-trans (suc y) a y (subst (suc y ≤_) (+-zero a) u) l))
  listed-from t a (suc n) y l u with a ≟ y
  ... | yes e = inl (cong (pay t) e)
  ... | no d  = inr (listed-from t (suc a) n y (strict a y l d) (subst (suc y ≤_) (+-suc a n) u))

  whole : (a z : Nat) → suc a ≤ z → a + suc (z - a) ≡ suc z
  whole a z p = trans (+-suc a (z - a)) (cong suc (trans (+-comm a (z - a)) (minus-restores z a (≤-trans a (suc a) z (≤-suc a a (≤-refl a)) p))))

  expand-to : (t : Nat) (a : Answer) → Proper a → (v : Payment) → v ∈ expand t a → Σ Nat λ y → In a y × (pay t y ≡ v)
  expand-to t none       p v ()
  expand-to t (one y)    p v (inl e)       = y , refl , e
  expand-to t (one y)    p v (inr ())
  expand-to t (span a z) p v i = let y , l , u , e = listed-to t a _ v i in y , (l , subst (suc y ≤_) (whole a z p) u) , e
  expand-to t (ends z)   p v (inl e)       = 0 , inl refl , e
  expand-to t (ends z)   p v (inr (inl e)) = z , inr refl , e
  expand-to t (ends z)   p v (inr (inr ()))

  expand-from : (t : Nat) (a : Answer) → Proper a → (y : Nat) → In a y → pay t y ∈ expand t a
  expand-from t none       p y ()
  expand-from t (one z)    p y e       = inl (cong (pay t) e)
  expand-from t (span a z) p y (l , u) = listed-from t a _ y l (subst (suc y ≤_) (sym (whole a z p)) u)
  expand-from t (ends z)   p y (inl e) = inl (cong (pay t) e)
  expand-from t (ends z)   p y (inr e) = inr (inl (cong (pay t) e))

  less : (t y z : Nat) → suc y ≤ z → z ≤ t → suc (t - z) ≤ t - y
  less t       y       zero    () q
  less zero    y       (suc z) p ()
  less (suc t) zero    (suc z) p q = minus-least t z t (subst (t ≤_) (+-comm t z) (subst (_≤ t + z) (+-zero t) (+-mono t t 0 z (≤-refl t) tt)))
  less (suc t) (suc y) (suc z) p q = less t y z p q

  listed-falls : (t a n k : Nat) → ((y : Nat) → a ≤ y → suc y ≤ a + n → y ≤ t) → suc (t - a) ≤ k → Falling k (listed t a n)
  listed-falls t a zero    k h p = tt
  listed-falls t a (suc zero)    k h p = p , tt
  listed-falls t a (suc (suc n)) k h p = p , listed-falls t (suc a) (suc n) (t - a) (λ y l u → h y (≤-trans a (suc a) y (≤-suc a a (≤-refl a)) l) (subst (suc y ≤_) (sym (+-suc a (suc n))) u))
    (less t a (suc a) (≤-refl a) (h (suc a) (≤-suc a a (≤-refl a)) (subst (suc (suc a) ≤_) (sym (trans (+-suc a (suc n)) (cong suc (+-suc a n)))) (subst (_≤ a + n) (+-zero a) (+-mono a a 0 n (≤-refl a) tt)))))

  first-below : (t y : Nat) → suc (t - y) ≤ suc t
  first-below t y = minus-least t y t (+-mono 0 y t t tt (≤-refl t))

  expand-falls : (t : Nat) (a : Answer) → Proper a → ((y : Nat) → In a y → y ≤ t) → Falling (suc t) (expand t a)
  expand-falls t none       p h = tt
  expand-falls t (one y)    p h = first-below t y , tt
  expand-falls t (span a z) p h = listed-falls t a _ (suc t) (λ y l u → h y (l , subst (suc y ≤_) (whole a z p) u)) (first-below t a)
  expand-falls t (ends z)   p h = first-below t 0 , less t 0 z (≤-trans 1 2 z tt p) (h z (inr refl)) , tt

------------------------------------------------------------------------
-- Prices and solutions agree

private
  -- The payment that is meant by y, and back.
  affordable-returned : (t b c f y : Nat) → Affordable t b c f y → Returned t b c f (pay t y)
  affordable-returned t b c f y ((p , q , r) , a) = minus-least t y b (subst (t ≤_) (+-comm b y) r) , p , minus-restores t y q
    , subst (λ n → price t b c y ≤ n + f) (sym (minus-restores t y q)) a

  returned-affordable : (t b c f x y : Nat) → Returned t b c f (x , y) → Affordable t b c f y × (pay t y ≡ (x , y))
  returned-affordable t b c f x y (p , q , e , r) =
    ((q , subst (y ≤_) e (+-mono 0 x y y tt (≤-refl y)) , subst (_≤ b + y) e (+-mono x b y y p (≤-refl y)))
      , subst (λ n → (b + c) + (positive n + positive y) ≤ t + f) (sym left) (subst (λ n → (b + c) + (positive x + positive y) ≤ n + f) e r))
    , cong (_, y) left
    where
    left : t - y ≡ x
    left = trans (cong (_- y) (trans (sym e) (+-comm x y))) (plus-minus y x)

------------------------------------------------------------------------
-- The status: the longest path draws 0 twice, for b + c

private
  walk-ends : {A : Set} (c f b : Nat) (K : Nat → Nat → Outcome A) → ((x g : Nat) → status (K x g) ≡ finished (leq c g))
            → status (walk f b K) ≡ finished (leq (b + c) f)
  walk-ends c f       zero    K h = h zero f
  walk-ends c zero    (suc b) K h = refl
  walk-ends c (suc f) (suc b) K h = trans (cong (λ s → both s (status (walk f b K))) (h (suc b) f)) (by (or-less c f))
    where
    by : (c ≤ f) ⊎ (suc f ≤ c) → both (finished (leq c f)) (status (walk f b K)) ≡ finished (leq (b + c) f)
    by (inl p) = trans (cong (λ d → both (finished d) (status (walk f b K))) (leq-yes c f p)) (walk-ends c f b K h)
    by (inr q) = trans (cong (λ d → both (finished d) (status (walk f b K))) (leq-no c f q))
      (cong finished (sym (leq-no (b + c) f (≤-trans (suc f) c (b + c) q (+-mono 0 b c c tt (≤-refl c))))))

reference-ends : (t b c fuel : Nat) → status (reference t b c fuel) ≡ finished (leq (b + c) fuel)
reference-ends t b c fuel = walk-ends c fuel b _ λ x g →
  trans (walk-ends 0 g c _ λ y h → tested (x + y == t) (x , y)) (cong (λ n → finished (leq n g)) (+-zero c))
  where
  tested : (d : Bool) (v : Payment) → status (select d v) ≡ exhausted
  tested true  v = refl
  tested false v = refl

------------------------------------------------------------------------
-- The theorem

expansion : (t b c fuel : Nat) → answers (reference t b c fuel) ≡ expand t (affordable t b c fuel)
expansion t b c fuel = same-list (suc b) (suc t) _ _ (reference-falls t b c fuel)
  (expand-falls t a (proper h) λ y i → fst (snd (fst (sound h y i)))) into back
  where
  a = affordable t b c fuel
  h = affordable-right t b c fuel
  into : (v : Payment) → v ∈ answers (reference t b c fuel) → v ∈ expand t a
  into (x , y) i = let g , e = returned-affordable t b c fuel x y (returned-to t b c fuel (x , y) i) in
    subst (_∈ expand t a) e (expand-from t a (proper h) y (complete h y g))
  back : (v : Payment) → v ∈ expand t a → v ∈ answers (reference t b c fuel)
  back v i = let y , j , e = expand-to t a (proper h) v i in
    subst (_∈ answers (reference t b c fuel)) e (returned-from t b c fuel (pay t y) (affordable-returned t b c fuel y (sound h y j)))

direct : (t b c fuel : Nat) → Outcome Payment
direct t b c fuel = outcome (expand t (affordable t b c fuel)) (finished (leq (b + c) fuel))

same-outcome : (t b c fuel : Nat) → reference t b c fuel ≡ direct t b c fuel
same-outcome t b c fuel = trans (cong (λ vs → outcome vs (status (reference t b c fuel))) (expansion t b c fuel))
  (cong (outcome (expand t (affordable t b c fuel))) (reference-ends t b c fuel))

ends-from : (t b c fuel : Nat) → b + c ≤ fuel → status (reference t b c fuel) ≡ exhausted
ends-from t b c fuel p = trans (reference-ends t b c fuel) (cong finished (leq-yes (b + c) fuel p))

cut-below : (t b c fuel : Nat) → suc fuel ≤ b + c → status (reference t b c fuel) ≡ cut
cut-below t b c fuel p = trans (reference-ends t b c fuel) (cong finished (leq-no (b + c) fuel p))

------------------------------------------------------------------------
-- The count

size : {A : Set} → List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

counted : (t b c fuel : Nat) → size (answers (reference t b c fuel)) ≡ count (affordable t b c fuel)
counted t b c fuel = trans (cong size (expansion t b c fuel)) (by (affordable t b c fuel))
  where
  listed-size : (a n : Nat) → size (listed t a n) ≡ n
  listed-size a zero    = refl
  listed-size a (suc n) = cong suc (listed-size (suc a) n)
  by : (a : Answer) → size (expand t a) ≡ count a
  by none       = refl
  by (one _)    = refl
  by (span a z) = listed-size a (count (span a z))
  by (ends _)   = refl
