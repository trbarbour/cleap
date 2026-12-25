{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12D, the direct solution compared with two bounded draws and a test. The
-- reference uses CA10F's walk; `replay` uses the interval and never searches. They are
-- the same outcome at EVERY fuel: list, order and status. The walk is local here.
-- Nothing is said of a generated program.
module CA12D.Replay where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; _≅_; iso; to; from; id≅; _⊎≅_; _∘≅_; _≟_; yes; no)
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; answers; status; both; join; Exhausted; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA10F.Closed using (walk; single)
open import CA11E.Price using (≤-antisym)
open import CA12D.Numbers
open import CA12D.Interval

------------------------------------------------------------------------
-- The reference: draw x from b, then y from c with the fuel that is left, then test

select : Bool → Payment → Outcome Payment
select true  v = single v
select false v = outcome [] exhausted

test : (t x y : Nat) → Outcome Payment
test t x y = select (x + twice y == t) (x , y)

second : (t c x fuel : Nat) → Outcome Payment
second t c x fuel = walk fuel c λ y _ → test t x y

reference : (t b c fuel : Nat) → Outcome Payment
reference t b c fuel = walk fuel b λ x left → second t c x left

------------------------------------------------------------------------
-- The replay

-- 1 for a number that isn't 0. Zero comes free with 1, so only the others pay for it.
positive : Nat → Nat
positive zero    = 0
positive (suc _) = 1

-- The price of a solution is b + c - t + y + [x > 0] + [y > 0]. Here t is on the other
-- side, so that nothing is subtracted.
charge : (b c : Nat) → Payment → Nat
charge b c (x , y) = b + (c + (y + (positive x + positive y)))

affordable : (t b c fuel : Nat) → Payment → Bool
affordable t b c fuel v = leq (charge b c v) (t + fuel)

put : {A : Set} → Bool → A → List A → List A
put true  x xs = x ∷ xs
put false x xs = xs

filter : {A : Set} → (A → Bool) → List A → List A
filter q []       = []
filter q (x ∷ xs) = put (q x) x (filter q xs)

finished : Bool → Status
finished true  = exhausted
finished false = cut

-- The status doesn't look at the list: the longest path draws 0 twice, for b + c.
replay : (t b c fuel : Nat) → Outcome Payment
replay t b c fuel = outcome (filter (affordable t b c fuel) (interval t b c)) (finished (leq (b + c) fuel))

------------------------------------------------------------------------
-- The status

private
  both-finished : (b c f : Nat) → both (finished (leq c f)) (finished (leq (b + c) f)) ≡ finished (leq (b + c) f)
  both-finished b c f with or-less c f
  ... | inl p = cong (λ s → both (finished s) (finished (leq (b + c) f))) (leq-yes c f p)
  ... | inr q = trans (cong (λ s → both (finished s) (finished (leq (b + c) f))) (leq-no c f q))
                  (cong finished (sym (leq-no (b + c) f (≤-trans (suc f) c (b + c) q (+-mono 0 b c c tt (≤-refl c))))))

  -- The rest of each path takes c, whichever number was drawn.
  walk-status : {A : Set} (c f b : Nat) (K : Nat → Nat → Outcome A) → ((x g : Nat) → status (K x g) ≡ finished (leq c g))
              → status (walk f b K) ≡ finished (leq (b + c) f)
  walk-status c f       zero    K h = h zero f
  walk-status c zero    (suc b) K h = refl
  walk-status c (suc f) (suc b) K h = trans (two (h (suc b) f) (walk-status c f b K h)) (both-finished b c f)
    where
    two : {p p′ q q′ : Status} → p ≡ p′ → q ≡ q′ → both p q ≡ both p′ q′
    two refl refl = refl

  select-status : (s : Bool) (v : Payment) → status (select s v) ≡ exhausted
  select-status true  v = refl
  select-status false v = refl

reference-status : (t b c fuel : Nat) → status (reference t b c fuel) ≡ finished (leq (b + c) fuel)
reference-status t b c fuel = walk-status c fuel b _ λ x g →
  trans (walk-status 0 g c _ λ y h → select-status (x + twice y == t) (x , y)) (cong (λ c → finished (leq c g)) (+-zero c))

-- The reference is exhausted exactly from b + c on, at zero bounds too.
finishes : (t b c fuel : Nat) → b + c ≤ fuel → status (reference t b c fuel) ≡ exhausted
finishes t b c fuel p = trans (reference-status t b c fuel) (cong finished (leq-yes (b + c) fuel p))

stays-cut : (t b c fuel : Nat) → suc fuel ≤ b + c → status (reference t b c fuel) ≡ cut
stays-cut t b c fuel p = trans (reference-status t b c fuel) (cong finished (leq-no (b + c) fuel p))

------------------------------------------------------------------------
-- The second draw

private
  empty : {A : Set} (xs : List A) → ({v : A} → v ∈ xs → ⊥) → xs ≡ []
  empty []       h = refl
  empty (x ∷ xs) h = ⊥-elim (h (inl refl))

  append : {A : Set} {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → (xs ++ ys) ≡ (xs′ ++ ys′)
  append refl refl = refl

  fails : (t x y : Nat) → (x + twice y ≡ t → ⊥) → answers (test t x y) ≡ []
  fails t x y d = cong (λ s → answers (select s (x , y))) (==-other (x + twice y) t d)

  passes : (t x y : Nat) → x + twice y ≡ t → answers (test t x y) ≡ (x , y) ∷ []
  passes t x y e = cong (λ s → answers (select s (x , y))) (==-same (x + twice y) t e)

  misses : (t c x f : Nat) → ((y : Nat) → y ≤ c → x + twice y ≡ t → ⊥) → answers (second t c x f) ≡ []
  misses t zero    x f       d = fails t x 0 (d 0 tt)
  misses t (suc c) x zero    d = refl
  misses t (suc c) x (suc f) d = append (fails t x (suc c) (d (suc c) (≤-refl c))) (misses t c x f λ y p → d y (≤-suc y c p))

  -- Drawing k from c costs c for 0, and c - k + 1 for the others.
  within : (c k f : Nat) → Bool
  within c k f = leq (c + positive k) (k + f)

  only-k : (x k y : Nat) {t : Nat} → x + twice k ≡ t → x + twice y ≡ t → y ≡ k
  only-k x k y e e′ = twice-injective y k (+-cancel x (trans e′ (sym e)))

  hits : (t c x k f : Nat) → x + twice k ≡ t → k ≤ c → answers (second t c x f) ≡ put (within c k f) (x , k) []
  hits t zero    x zero f       e p = passes t x 0 e
  hits t zero    x (suc k) f    e ()
  hits t (suc c) x k    zero    e p = cong (λ s → put s (x , k) []) (sym (leq-no (suc c + positive k) (k + 0) (dear k p)))
    where
    dear : (k : Nat) → k ≤ suc c → suc (k + 0) ≤ suc c + positive k
    dear zero    p = tt
    dear (suc k) p = subst (_≤ c + 1) (sym (+-zero (suc k))) (subst (suc k ≤_) (sym (+-suc c 0)) (≤-trans k c (c + 0) p (reflexive (sym (+-zero c)))))
  hits t (suc c) x k    (suc f) e p with k ≟ suc c
  ... | yes q = subst (λ k → answers (second t (suc c) x (suc f)) ≡ put (within (suc c) k (suc f)) (x , k) []) (sym q)
                  (trans (append (passes t x (suc c) e′) (misses t c x f λ y r i → not-above c (subst (_≤ c) (only-k x (suc c) y e′ i) r)))
                    (cong (λ s → put s (x , suc c) []) (sym (leq-yes (c + 1) (c + suc f) (+-mono c c 1 (suc f) (≤-refl c) tt)))))
    where
    e′ : x + twice (suc c) ≡ t
    e′ = subst (λ k → x + twice k ≡ t) q e
  ... | no ¬q = trans (append (fails t x (suc c) λ i → ¬q (sym (only-k x k (suc c) e i))) (hits t c x k f e (strict k (suc c) p ¬q)))
                  (cong (λ n → put (leq (suc (c + positive k)) n) (x , k) []) (sym (+-suc k f)))

------------------------------------------------------------------------
-- What one more coin of the first kind adds to the interval

private
  low-at : (t x k : Nat) → x + twice k ≡ t → lowest t x ≡ k
  low-at t x k e = trans (cong (λ d → halve (suc d)) (trans (cong (_- x) (sym e)) (plus-minus x (twice k)))) (halve-odd k)

  low-after : (t b k : Nat) → suc b + twice k ≡ t → lowest t b ≡ suc k
  low-after t b k e = trans (cong (λ d → halve (suc d)) (trans (cong (_- b) (trans (sym e) (sym (+-suc b (twice k))))) (plus-minus b (suc (twice k)))))
    (trans (halve-step (twice k)) (cong suc (halve-even k)))

  from-at : (t b c low : Nat) → lowest t b ≡ low → interval t b c ≡ payments t low (suc (highest t c) - low)
  from-at t b c low e = trans (unguarded t (lowest t b) (highest t c)) (cong (λ l → payments t l (suc (highest t c) - l)) e)

  starts : (t x c k : Nat) → x + twice k ≡ t → k ≤ c → interval t x c ≡ (x , k) ∷ payments t (suc k) (highest t c - k)
  starts t x c k e p = trans (from-at t x c k (low-at t x k e))
    (trans (cong (payments t k) (suc-minus (highest t c) k (highest-greatest t c k p (subst (twice k ≤_) e (+-mono 0 x (twice k) (twice k) tt (≤-refl (twice k)))))))
      (cong (λ x → (x , k) ∷ payments t (suc k) (highest t c - k)) (trans (cong (_- twice k) (trans (sym e) (+-comm x (twice k)))) (plus-minus (twice k) x))))

  high-below : (t c : Nat) → highest t c ≤ c
  high-below t c = fst (highest-fits t c (highest t c) (≤-refl (highest t c)))

  too-high : (t x c k : Nat) → x + twice k ≡ t → suc c ≤ k → interval t x c ≡ []
  too-high t x c k e q = trans (from-at t x c k (low-at t x k e))
    (cong (payments t k) (none-left (suc (highest t c)) k (≤-trans (suc (highest t c)) (suc c) k (high-below t c) q)))

  -- No pair with b + 1 coins: the interval stays as it is.
  unchanged : (t b c : Nat) → ((y : Nat) → suc b + twice y ≡ t → ⊥) → interval t (suc b) c ≡ interval t b c
  unchanged t b c d = trans (from-at t (suc b) c (lowest t b) same-low) (sym (from-at t b c (lowest t b) refl))
    where
    L = lowest t (suc b)
    same-low : L ≡ lowest t b
    same-low = ≤-antisym L (lowest t b)
      (lowest-least t (suc b) (lowest t b) (≤-suc t _ (lowest-covers t b (lowest t b) (≤-refl (lowest t b)))))
      (lowest-least t b L (strict t (suc b + twice L) (lowest-covers t (suc b) L (≤-refl L)) λ e → d L (sym e)))

  -- One pair with b + 1 coins: it comes first.
  one-more : (t b c k : Nat) → suc b + twice k ≡ t → k ≤ c → interval t (suc b) c ≡ (suc b , k) ∷ interval t b c
  one-more t b c k e p = trans (starts t (suc b) c k e p) (cong ((suc b , k) ∷_) (sym (from-at t b c (suc k) (low-after t b k e))))

  one-too-many : (t b c k : Nat) → suc b + twice k ≡ t → suc c ≤ k → interval t (suc b) c ≡ interval t b c
  one-too-many t b c k e q = trans (too-high t (suc b) c k e q) (sym (trans (from-at t b c (suc k) (low-after t b k e))
    (cong (payments t (suc k)) (none-left (highest t c) k (≤-trans (highest t c) c k (high-below t c) (≤-trans c (suc c) k (≤-suc c c (≤-refl c)) q))))))

  only-zero : (t c k : Nat) → twice k ≡ t → k ≤ c → interval t 0 c ≡ (0 , k) ∷ []
  only-zero t c k e p = trans (starts t 0 c k e p) (cong (λ n → (0 , k) ∷ payments t (suc k) n) (none-left (highest t c) k high))
    where
    high : highest t c ≤ k
    high = subst (highest t c ≤_) (trans (cong halve (sym e)) (halve-even k))
      (halve-greatest (highest t c) t (snd (highest-fits t c (highest t c) (≤-refl (highest t c)))))

------------------------------------------------------------------------
-- Prices

private
  regroup : (c k p : Nat) → c + (k + p) ≡ k + (c + p)
  regroup c k p = +-swap c k p

  -- What `within` says of the second draw, `affordable` says of the pair.
  first-free : (t c k f : Nat) → twice k ≡ t → affordable t 0 c f (0 , k) ≡ within c k f
  first-free t c k f e = trans (cong (λ t → leq (c + (k + positive k)) (t + f)) (sym e))
    (trans (two leq (regroup c k (positive k)) (+-assoc k k f)) (leq-cancel k (c + positive k) (k + f)))
    where
    two : {A B C : Set} (g : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → g a b ≡ g a′ b′
    two g refl refl = refl

  first-paid : (t b c k f : Nat) → suc b + twice k ≡ t → affordable t (suc b) c (suc f) (suc b , k) ≡ within c k f
  first-paid t b c k f e = trans (cong (λ t → leq (charge (suc b) c (suc b , k)) (t + suc f)) (sym e))
    (trans (two leq left-side right-side) (leq-cancel (suc b + suc k) (c + positive k) (k + f)))
    where
    two : {A B C : Set} (g : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → g a b ≡ g a′ b′
    two g refl refl = refl
    left-side : charge (suc b) c (suc b , k) ≡ (suc b + suc k) + (c + positive k)
    left-side = trans (cong (suc b +_) (trans (cong (c +_) (+-suc k (positive k))) (regroup c (suc k) (positive k))))
      (sym (+-assoc (suc b) (suc k) (c + positive k)))
    right-side : (suc b + twice k) + suc f ≡ (suc b + suc k) + (k + f)
    right-side = trans (+-assoc (suc b) (twice k) (suc f))
      (trans (cong (suc b +_) (trans (+-suc (twice k) f) (cong suc (+-assoc k k f)))) (sym (+-assoc (suc b) (suc k) (k + f))))

  -- One more coin allowed and one more unit of fuel: nothing else changes its price.
  shifted : (t b c f : Nat) (v : Payment) → affordable t (suc b) c (suc f) v ≡ affordable t b c f v
  shifted t b c f v = cong (leq (suc (charge b c v))) (+-suc t f)

-- A solution's charge is never below t, so the difference is a number and not a truncation.
charge-covers : (t b c : Nat) (v : Payment) → Solution t b c v → t ≤ charge b c v
charge-covers t b c (x , y) (p , q , e) = subst (_≤ charge b c (x , y)) e
  (+-mono x b (twice y) _ p (+-mono y c y _ q (subst (_≤ y + (positive x + positive y)) (+-zero y) (+-mono y y 0 _ (≤-refl y) tt))))

price : (t b c : Nat) → Payment → Nat
price t b c v = charge b c v - t

price-law : (t b c : Nat) (v : Payment) → Solution t b c v → price t b c v + t ≡ charge b c v
price-law t b c v s = minus-restores (charge b c v) t (charge-covers t b c v s)

private
  dear-first : (t b c : Nat) (v : Payment) → Solution t (suc b) c v → suc t ≤ charge (suc b) c v
  dear-first t b c (x , y) (p , q , e) = subst (λ n → suc n ≤ charge (suc b) c (x , y)) e
    (≤-trans (x + twice y) ((b + positive x) + (c + y)) _ (+-mono x (b + positive x) (twice y) (c + y) (split x p) (+-mono y c y y q (≤-refl y)))
      (subst ((b + positive x) + (c + y) ≤_) (sym rearranged) (≤-more ((b + positive x) + (c + y)) (positive y))))
    where
    split : (x : Nat) → x ≤ suc b → x ≤ b + positive x
    split zero    p = tt
    split (suc x) p = subst (suc x ≤_) (sym (trans (+-suc b 0) (cong suc (+-zero b)))) p
    ≤-more : (m n : Nat) → m ≤ m + n
    ≤-more zero    n = tt
    ≤-more (suc m) n = ≤-more m n
    rearranged : b + (c + (y + (positive x + positive y))) ≡ ((b + positive x) + (c + y)) + positive y
    rearranged = trans (cong (b +_) (trans (cong (c +_) (+-swap y (positive x) (positive y))) (+-swap c (positive x) (y + positive y))))
      (trans (sym (+-assoc b (positive x) _)) (trans (cong ((b + positive x) +_) (sym (+-assoc c y (positive y)))) (sym (+-assoc (b + positive x) (c + y) (positive y)))))

------------------------------------------------------------------------
-- A filter keeps the positions that pass

private
  filter-same : {A : Set} (q r : A → Bool) → ((x : A) → q x ≡ r x) → (xs : List A) → filter q xs ≡ filter r xs
  filter-same q r h []       = refl
  filter-same q r h (x ∷ xs) = trans (cong (λ b → put b x (filter q xs)) (h x)) (cong (put (r x) x) (filter-same q r h xs))

  put≅ : {A : Set} {v x : A} {ys : List A} (b : Bool) → v ∈ put b x ys ≅ ((x ≡ v) × Holds b) ⊎ (v ∈ ys)
  put≅ true  = iso (λ { (inl p) → inl (p , tt) ; (inr m) → inr m }) (λ { (inl (p , _)) → inl p ; (inr m) → inr m })
    (λ { (inl p) → refl ; (inr m) → refl }) (λ { (inl (p , tt)) → refl ; (inr m) → refl })
  put≅ false = iso inr (λ { (inl (_ , ())) ; (inr m) → m }) (λ _ → refl) (λ { (inl (_ , ())) ; (inr m) → refl })

∈-filter : {A : Set} {v : A} (q : A → Bool) (xs : List A) → v ∈ filter q xs ≅ (v ∈ xs) × Holds (q v)
∈-filter q []       = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
∈-filter q (x ∷ xs) = put≅ (q x) ∘≅ (id≅ ⊎≅ ∈-filter q xs) ∘≅ iso
  (λ { (inl (refl , h)) → inl refl , h ; (inr (m , h)) → inr m , h })
  (λ { (inl refl , h) → inl (refl , h) ; (inr m , h) → inr (m , h) })
  (λ { (inl (refl , h)) → refl ; (inr (m , h)) → refl })
  (λ { (inl refl , h) → refl ; (inr m , h) → refl })

private
  -- Without fuel no solution is paid for, once there is a choice in the first draw.
  nothing-free : (t b c : Nat) → filter (affordable t (suc b) c 0) (interval t (suc b) c) ≡ []
  nothing-free t b c = empty _ λ {v} m →
    let i , h = to (∈-filter (affordable t (suc b) c 0) (interval t (suc b) c)) m in
    not-above t (≤-trans (suc t) (charge (suc b) c v) t (dear-first t b c v (found t (suc b) c i))
      (subst (charge (suc b) c v ≤_) (+-zero t) (leq→≤ (charge (suc b) c v) (t + 0) h)))

------------------------------------------------------------------------
-- The two are the same

reference-answers : (t b c fuel : Nat) → answers (reference t b c fuel) ≡ filter (affordable t b c fuel) (interval t b c)
reference-answers t zero c f with paired 0 t
... | inr d = trans (misses t c 0 f λ y _ → d y) (sym (cong (filter (affordable t 0 c f)) (empty (interval t 0 c) λ {v} m → none v (found t 0 c m))))
  where
  none : (v : Payment) → Solution t 0 c v → ⊥
  none (zero , y) (_ , _ , e) = d y e
... | inl (k , e) with or-less k c
...   | inl p = trans (hits t c 0 k f e p) (sym (trans (cong (filter (affordable t 0 c f)) (only-zero t c k e p))
                  (cong (λ b → put b (0 , k) []) (first-free t c k f e))))
...   | inr q = trans (misses t c 0 f λ y r i → not-above c (≤-trans (suc c) k c q (subst (_≤ c) (only-k 0 k y e i) r)))
                  (sym (cong (filter (affordable t 0 c f)) (too-high t 0 c k e q)))
reference-answers t (suc b) c zero    = sym (nothing-free t b c)
reference-answers t (suc b) c (suc f) = trans (join-answers (second t c (suc b) f) (reference t b c f)) (step (paired (suc b) t))
  where
  join-answers : (o o′ : Outcome Payment) → answers (join o o′) ≡ answers o ++ answers o′
  join-answers o o′ = refl
  smaller-bound : filter (affordable t b c f) (interval t b c) ≡ filter (affordable t (suc b) c (suc f)) (interval t b c)
  smaller-bound = sym (filter-same _ _ (shifted t b c f) (interval t b c))
  rest : answers (reference t b c f) ≡ filter (affordable t (suc b) c (suc f)) (interval t b c)
  rest = trans (reference-answers t b c f) smaller-bound
  step : _ ⊎ _ → answers (second t c (suc b) f) ++ answers (reference t b c f) ≡ filter (affordable t (suc b) c (suc f)) (interval t (suc b) c)
  step (inr d) = trans (append (misses t c (suc b) f λ y _ → d y) rest)
    (cong (filter (affordable t (suc b) c (suc f))) (sym (unchanged t b c d)))
  step (inl (k , e)) with or-less k c
  ... | inl p = trans (append (hits t c (suc b) k f e p) rest)
    (trans (put-first (within c k f)) (sym (trans (cong (filter (affordable t (suc b) c (suc f))) (one-more t b c k e p))
      (cong (λ s → put s (suc b , k) (filter (affordable t (suc b) c (suc f)) (interval t b c))) (first-paid t b c k f e)))))
    where
    put-first : {A : Set} {x : A} {ys : List A} (s : Bool) → put s x [] ++ ys ≡ put s x ys
    put-first true  = refl
    put-first false = refl
  ... | inr q = trans (append (misses t c (suc b) f λ y r i → not-above c (≤-trans (suc c) k c q (subst (_≤ c) (only-k (suc b) k y e i) r))) rest)
    (cong (filter (affordable t (suc b) c (suc f))) (sym (one-too-many t b c k e q)))

-- For every target, both bounds and every fuel: the same list in the same order, and the same status.
same-outcome : (t b c fuel : Nat) → reference t b c fuel ≡ replay t b c fuel
same-outcome t b c fuel = both-parts (reference-answers t b c fuel) (reference-status t b c fuel)
  where
  both-parts : {o o′ : Outcome Payment} → answers o ≡ answers o′ → status o ≡ status o′ → o ≡ o′
  both-parts refl refl = refl

------------------------------------------------------------------------
-- What the reference returns, by the specification and the price alone

private
  holds≅ : (m n t : Nat) → Holds (leq m (t + n)) ≅ ((m - t) ≤ n)
  holds≅ m n t = iso (λ h → minus-least m t n (leq→≤ m (t + n) h)) (λ p → ≤→leq m (t + n) (minus-bounds m t n p))
    (λ h → Holds-prop (leq m (t + n)) _ h) (λ p → ≤-prop (m - t) n _ p)
    where open import CA11E.Price using (≤-prop)

-- A payment is returned at a fuel in as many ways as it is a solution with a price within it: once or not at all.
returned≅ : (t b c fuel : Nat) {v : Payment} → v ∈ answers (reference t b c fuel) ≅ Solution t b c v × (price t b c v ≤ fuel)
returned≅ t b c fuel {v} = subst (λ vs → v ∈ vs ≅ Solution t b c v × (price t b c v ≤ fuel)) (sym (reference-answers t b c fuel))
  (∈-filter (affordable t b c fuel) (interval t b c) ∘≅ ×≅ (interval≅ t b c) (holds≅ (charge b c v) fuel t))
  where open import Kics.Bag using (×≅)

-- From b + c on nothing is filtered away.
price-bound : (t b c : Nat) (v : Payment) → Solution t b c v → price t b c v ≤ b + c
price-bound t b c (x , y) (p , q , e) = minus-least (charge b c (x , y)) t (b + c)
  (subst (_≤ t + (b + c)) (+-assoc b c _) (subst ((b + c) + (y + (positive x + positive y)) ≤_) (+-comm (b + c) t)
    (+-mono (b + c) (b + c) _ t (≤-refl (b + c)) (subst (y + (positive x + positive y) ≤_) e coins))))
  where
  at-most : (n : Nat) → positive n ≤ n
  at-most zero    = tt
  at-most (suc n) = tt
  coins : y + (positive x + positive y) ≤ x + twice y
  coins = subst (_≤ x + twice y) (+-swap (positive x) y (positive y))
    (+-mono (positive x) x (y + positive y) (twice y) (at-most x) (+-mono y y (positive y) y (≤-refl y) (at-most y)))

all-returned : (t b c fuel : Nat) → b + c ≤ fuel → reference t b c fuel ≡ outcome (interval t b c) exhausted
all-returned t b c fuel p = trans (same-outcome t b c fuel) (both-parts (keeps-all (interval t b c) λ v m →
    from (holds≅ (charge b c v) fuel t) (≤-trans (price t b c v) (b + c) fuel (price-bound t b c v (found t b c m)) p))
  (cong finished (leq-yes (b + c) fuel p)))
  where
  both-parts : {xs ys : List Payment} {s s′ : Status} → xs ≡ ys → s ≡ s′ → outcome xs s ≡ outcome ys s′
  both-parts refl refl = refl
  keeps-all : (xs : List Payment) → ((v : Payment) → v ∈ xs → Holds (affordable t b c fuel v)) → filter (affordable t b c fuel) xs ≡ xs
  keeps-all []       h = refl
  keeps-all (x ∷ xs) h = trans (true-put (affordable t b c fuel x) (h x (inl refl))) (cong (x ∷_) (keeps-all xs λ v m → h v (inr m)))
    where
    true-put : (s : Bool) → Holds s → put s x (filter (affordable t b c fuel) xs) ≡ x ∷ filter (affordable t b c fuel) xs
    true-put true _ = refl

------------------------------------------------------------------------
-- A refutation isn't an exhausted search

-- With no solution the reference is empty; below b + c it is still cut, and says less than the refutation.
refuted-is-cut : (t b c fuel : Nat) → ((v : Payment) → Solution t b c v → ⊥) → suc fuel ≤ b + c → reference t b c fuel ≡ outcome [] cut
refuted-is-cut t b c fuel none p = both-parts (empty _ λ {v} m → none v (fst (to (returned≅ t b c fuel) m))) (stays-cut t b c fuel p)
  where
  both-parts : {o : Outcome Payment} → answers o ≡ [] → status o ≡ cut → o ≡ outcome [] cut
  both-parts refl refl = refl
