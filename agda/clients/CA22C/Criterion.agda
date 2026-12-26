{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22C, what that caller can tell. Of two places in one search it sees no difference
-- exactly if min (what is left, q + 1) is the same (`alike`, `told-apart`). So a place is
-- known from q transitions if at most q are left, and otherwise nothing is known but that.
--
-- One fixed list of requests is enough to see all of it (`steps`), whatever is charged. One
-- single request isn't: it tells only whether at most q are left (`single`).
module CA22C.Criterion where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA14G.Demand using (ticks; ask-is; within)
open import CA11J.Rounds
open import CA13D.Arithmetic using (_-_; ≤-cancel)
open import CA19J.Runs
open import CA20J.Remaining
open import CA20J.Checkpoint
open import CA22C.Observing

private variable
  A : Set

------------------------------------------------------------------------
-- Numbers

private
  minus-is : (a b : Nat) → (a + b) - a ≡ b
  minus-is zero    b = refl
  minus-is (suc a) b = minus-is a b

  least-right : (a b : Nat) → least a b ≤ b
  least-right zero    b       = tt
  least-right (suc a) zero    = tt
  least-right (suc a) (suc b) = least-right a b

  least-small : (a b : Nat) → a ≤ b → least a b ≡ a
  least-small zero    b       p = refl
  least-small (suc a) (suc b) p = cong suc (least-small a b p)

  least-large : (a b : Nat) → b ≤ a → least a b ≡ b
  least-large zero    zero    p = refl
  least-large (suc a) zero    p = refl
  least-large (suc a) (suc b) p = cong suc (least-large a b p)

  up-to : (a b : Nat) → b ≤ a + b
  up-to a b = ≤-both 0 a b b tt (≤-refl b)

  larger : (a b : Nat) → a ≤ a + b
  larger a b = subst (_≤ a + b) (+-zero a) (≤-both a a 0 b (≤-refl a) tt)

  compared : (m n : Nat) → (m ≤ n) ⊎ (suc n ≤ m)
  compared zero    n       = inl tt
  compared (suc m) zero    = inr tt
  compared (suc m) (suc n) = compared m n

  down : {a b : Nat} → suc a ≡ suc b → a ≡ b
  down = cong (_- 1)

-- The two ways to agree up to q + 1.
Alike : (q n m : Nat) → Set
Alike q n m = (n ≡ m) ⊎ ((suc q ≤ n) × (suc q ≤ m))

to-alike : (q n m : Nat) → least n (suc q) ≡ least m (suc q) → Alike q n m
to-alike q       zero    zero    e = inl refl
to-alike zero    (suc n) (suc m) e = inr (tt , tt)
to-alike (suc q) (suc n) (suc m) e = by (to-alike q n m (down e))
  where
  by : Alike q n m → Alike (suc q) (suc n) (suc m)
  by (inl e) = inl (cong suc e)
  by (inr p) = inr p

from-alike : (q n m : Nat) → Alike q n m → least n (suc q) ≡ least m (suc q)
from-alike q n .n (inl refl)    = refl
from-alike q n m  (inr (p , r)) = trans (least-large n (suc q) p) (sym (least-large m (suc q) r))

------------------------------------------------------------------------
-- The status shows whether something is left

left-status : Nat → Status
left-status zero    = exhausted
left-status (suc _) = cut

private
  as-session : (x : Session A) → status-of (resumed x) ≡ state-of x
  as-session (session ps ws) = refl

  shows : (n : Nat) (x : Session A) → Left n x → state-of x ≡ left-status n
  shows zero    x e = trans (sym (as-session x)) e
  shows (suc n) x e = trans (sym (as-session x)) (fst e)

  -- What a request uses, and what it leaves.
  after : (r : Request) (n : Nat) (x : Session A) → Left n x → Σ Nat λ m → (used-by r x + m ≡ n) × Left m (snd (more r x))
  after r n x e = let m , f = ends (resumed (snd (more r x))) in m , (Ends-once _ _ (resumed x) (one-left r m x f) e , f)

  allowed : (r : Request) (x : Session A) → used-by r x ≤ Request.quota r
  allowed (k answers-within q) x = within (ask-is by-one k q (resumed x))

------------------------------------------------------------------------
-- More left than the budget: it is `cut` every time

all-cut : Plan → List Status
all-cut stop          = []
all-cut (asks r next) = cut ∷ all-cut (next cut)

module _ (c : Charge) (fair : Fair c) where

  -- What is left stays larger than what the caller may still ask for.
  private
    still-more : (b u p n m : Nat) → u ≤ p → p ≤ b → u + m ≡ n → suc b ≤ n → suc (b - p) ≤ m
    still-more b u p n m u-p p-b e l = let d , f = remaining p b p-b ; g , h = remaining u p u-p in
      subst (λ z → suc z ≤ m) (sym (trans (cong (_- p) f) (minus-is p d)))
        (≤-trans (suc d) (suc (g + d)) m (up-to g d)
          (≤-cancel u (suc (g + d)) m (subst (_≤ u + m) (trans (cong suc (trans f (trans (cong (_+ d) h) (+-assoc′ u g d)))) (sym (+-suc u (g + d)))) (subst (suc b ≤_) (sym e) l))))
      where
      +-assoc′ : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
      +-assoc′ zero    b c = refl
      +-assoc′ (suc a) b c = cong suc (+-assoc′ a b c)

    has-some : (d m : Nat) → suc d ≤ m → left-status m ≡ cut
    has-some d (suc m) p = refl

  blind : (b n : Nat) (P : Plan) (x : Session A) → Left n x → suc b ≤ n → watched c b P x ≡ all-cut P
  blind b n stop                             x e l = refl
  blind b n (asks (k answers-within w) next) x e l = on (after r n x e)
    where
    r = k answers-within least w b
    y = snd (more r x)
    u = used-by r x
    p = c (least w b) u
    on : (Σ Nat λ m → (u + m ≡ n) × Left m y) → watched c b (asks (k answers-within w) next) x ≡ cut ∷ all-cut (next cut)
    on (m , (s , f)) = together (state-of y) (trans (shows m y f) (has-some (b - p) m more-left))
      where
      more-left : suc (b - p) ≤ m
      more-left = still-more b u p n m (fst (fair (least w b) u (allowed r x))) (≤-trans p (least w b) b (snd (fair (least w b) u (allowed r x))) (least-right w b)) s l
      together : (st : Status) → st ≡ cut → st ∷ watched c (b - p) (next st) y ≡ cut ∷ all-cut (next cut)
      together .cut refl = cong (cut ∷_) (blind (b - p) m (next cut) y f more-left)

------------------------------------------------------------------------
-- One transition at a time counts down

less : Nat → Nat
less n = n - 1

-- What `ones q` shows from a place with n left, and what `steps q` shows.
then-shows : (q n : Nat) → List Status
then-shows zero    n = []
then-shows (suc q) n = left-status (less n) ∷ then-shows q (less n)

countdown : (q n : Nat) → List Status
countdown q n = left-status n ∷ then-shows q n

private
  status-same : (n m : Nat) → left-status n ≡ left-status m → (n ≡ zero) × (m ≡ zero) ⊎ (Σ Nat λ n′ → Σ Nat λ m′ → (n ≡ suc n′) × (m ≡ suc m′))
  status-same zero    zero    e = inl (refl , refl)
  status-same (suc n) (suc m) e = inr (n , (m , (refl , refl)))

  first-of : List Status → Status
  first-of []       = cut
  first-of (s ∷ ss) = s
  rest-of : List Status → List Status
  rest-of []       = []
  rest-of (s ∷ ss) = ss

read-off : (q n m : Nat) → countdown q n ≡ countdown q m → least n (suc q) ≡ least m (suc q)
read-off q n m e = by q n m (status-same n m (cong first-of e)) (cong rest-of e)
  where
  by : (q n m : Nat) → (n ≡ zero) × (m ≡ zero) ⊎ (Σ Nat λ n′ → Σ Nat λ m′ → (n ≡ suc n′) × (m ≡ suc m′)) → then-shows q n ≡ then-shows q m → least n (suc q) ≡ least m (suc q)
  by q       n m (inl (refl , refl))             e = refl
  by zero    n m (inr (n′ , (m′ , (refl , refl)))) e = cong suc (trans (least-large n′ 0 tt) (sym (least-large m′ 0 tt)))
  by (suc q) n m (inr (n′ , (m′ , (refl , refl)))) e = cong suc (read-off q n′ m′ e)

private
  -- One request for one answer within one transition makes that transition.
  pace : (n : Nat) (x : Session A) → Left n x → Left (less n) (snd (more (1 answers-within 1) x))
  pace n x e = on n e (after (1 answers-within 1) n x e)
    where
    y = snd (more (1 answers-within 1) x)
    on : (n : Nat) → Left n x → (Σ Nat λ m → (used-by (1 answers-within 1) x + m ≡ n) × Left m y) → Left (less n) y
    on zero    e (m , (s , f)) = subst (λ n → Left n y) (none (used-by (1 answers-within 1) x) m s) f
      where
      none : (u m : Nat) → u + m ≡ zero → m ≡ zero
      none zero m s = s
    on (suc n) e (m , (s , f)) = subst (λ n → Left n y) (≤-antisym m n m-n (n-m (used-by (1 answers-within 1) x) (allowed (1 answers-within 1) x) s)) f
      where
      n-m : (u : Nat) → u ≤ 1 → u + m ≡ suc n → n ≤ m
      n-m zero       p s = subst (n ≤_) (sym s) (≤-suc n n (≤-refl n))
      n-m (suc zero) p s = ≤-is (sym (down s))
      over : status-of (ticks by-one n (resumed y)) ≡ exhausted
      over = trans (cong (λ r → status-of (ticks by-one n (resumed (snd r)))) (to-the-last 1 1 x tt))
        (trans (cong (λ r → state-of (snd r)) (sym (stepped-+ 1 n x))) (over-by (suc n) (suc n) (resumed x) e (≤-refl n)))
      m-n : m ≤ n
      m-n = by-then m n (resumed y) f over

  unmoved : (x : Session A) → snd (more (0 answers-within 0) x) ≡ x
  unmoved x@(session ps ws) = cong snd (to-the-last 0 0 x tt)

module _ (c : Charge) (fair : Fair c) where

  private
    at-most-one : (p b : Nat) → p ≤ 1 → b ≤ suc b - p
    at-most-one zero       b h = ≤-suc b b (≤-refl b)
    at-most-one (suc zero) b h = ≤-refl b

    ones-show : (q b n : Nat) (x : Session A) → q ≤ b → Left n x → watched c b (fixed (ones q)) x ≡ then-shows q n
    ones-show zero    b       n x p e = refl
    ones-show (suc q) (suc b) n x p e = together (shows (less n) y (pace n x e))
      where
      y = snd (more (1 answers-within 1) x)
      b′ = suc b - c 1 (used-by (1 answers-within 1) x)
      together : state-of y ≡ left-status (less n) → state-of y ∷ watched c b′ (fixed (ones q)) y ≡ left-status (less n) ∷ then-shows q (less n)
      together s = trans (cong (_∷ watched c b′ (fixed (ones q)) y) s) (cong (left-status (less n) ∷_)
        (ones-show q b′ (less n) y (≤-trans q b b′ p (at-most-one (c 1 (used-by (1 answers-within 1) x)) b (snd (fair 1 (used-by (1 answers-within 1) x) (allowed (1 answers-within 1) x))))) (pace n x e)))

  steps-show : (q n : Nat) (x : Session A) → Left n x → watched c q (fixed (steps q)) x ≡ countdown q n
  steps-show q n x e = trans (cong (λ y → state-of y ∷ watched c b′ (fixed (ones q)) y) (unmoved x))
    (trans (cong (_∷ watched c b′ (fixed (ones q)) x) (shows n x e)) (cong (left-status n ∷_) (ones-show q b′ n x same e)))
    where
    u = used-by (0 answers-within 0) x
    b′ = q - c 0 u
    same : q ≤ b′
    same = free (c 0 u) (snd (fair 0 u (allowed (0 answers-within 0) x)))
      where
      free : (p : Nat) → p ≤ 0 → q ≤ q - p
      free zero h = ≤-refl q

------------------------------------------------------------------------
-- A list of requests whose quotas are together at most q

quota-is-fair : Fair by-quota
quota-is-fair quota made p = p , ≤-refl quota

work-is-fair : Fair by-work
work-is-fair quota made p = ≤-refl made , p

-- For it the budget never cuts a quota.
as-listed : (b : Nat) (rs : List Request) (x : Session A) → quotas rs ≤ b → watched by-quota b (fixed rs) x ≡ statuses rs x
as-listed b []                          x p = refl
as-listed b ((k answers-within w) ∷ rs) x p = on (least w b) (least-small w b (≤-trans w (w + quotas rs) b (larger w (quotas rs)) p))
  where
  on : (v : Nat) → v ≡ w → state-of (snd (more (k answers-within v) x)) ∷ watched by-quota (b - v) (fixed rs) (snd (more (k answers-within v) x)) ≡ statuses ((k answers-within w) ∷ rs) x
  on .w refl = cong (state-of (snd (more (k answers-within w) x)) ∷_) (as-listed (b - w) rs (snd (more (k answers-within w) x)) rest)
    where
    rest : quotas rs ≤ b - w
    rest = let d , e = remaining (w + quotas rs) b p in subst (λ z → quotas rs ≤ z - w) (sym (trans e (assoc w (quotas rs) d))) (subst (quotas rs ≤_) (sym (minus-is w (quotas rs + d))) (larger (quotas rs) d))
      where
      assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
      assoc zero    b c = refl
      assoc (suc a) b c = cong suc (assoc a b c)

steps-cost : (q : Nat) → quotas (steps q) ≡ q
steps-cost zero    = refl
steps-cost (suc q) = cong suc (steps-cost q)

------------------------------------------------------------------------
-- Two places in one search

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

  place : List Request → Session A
  place rs = snd (serve rs x₀)

  still-left : List Request → Nat
  still-left rs = fst (ends (resumed (place rs)))

  private
    is-still-left : (rs : List Request) → Left (still-left rs) (place rs)
    is-still-left rs = snd (ends (resumed (place rs)))

  -- In CA20J's terms: what the whole search has, without the number that is stored.
  left-is : (rs : List Request) → spent rs x₀ + still-left rs ≡ all-of-it first t
  left-is rs = Ends-once _ _ (resumed x₀) (serve-ends rs (still-left rs) x₀ (is-still-left rs)) (snd (ends (resumed x₀)))

  -- As much left is the same place. This needs that both are in one search from one start.
  same-place : (rs rs′ : List Request) → still-left rs ≡ still-left rs′ → place rs ≡ place rs′
  same-place rs rs′ e = cong snd (trans (serve-is rs x₀) (trans (cong (λ T → stepped T x₀) same) (sym (serve-is rs′ x₀))))
    where
    cancel : (a b n : Nat) → a + n ≡ b + n → a ≡ b
    cancel a b zero    e = trans (sym (+-zero a)) (trans e (+-zero b))
    cancel a b (suc n) e = cancel a b n (down (trans (sym (+-suc a n)) (trans e (+-suc b n))))
    same : spent rs x₀ ≡ spent rs′ x₀
    same = cancel (spent rs x₀) (spent rs′ x₀) (still-left rs) (trans (left-is rs) (trans (sym (left-is rs′)) (cong (spent rs′ x₀ +_) (sym e))))

  module _ (c : Charge) (fair : Fair c) where

    -- The same up to q + 1: no plan sees a difference.
    alike : (q : Nat) (rs rs′ : List Request) → least (still-left rs) (suc q) ≡ least (still-left rs′) (suc q) → (P : Plan) → watched c q P (place rs) ≡ watched c q P (place rs′)
    alike q rs rs′ e P = by (to-alike q (still-left rs) (still-left rs′) e)
      where
      by : Alike q (still-left rs) (still-left rs′) → watched c q P (place rs) ≡ watched c q P (place rs′)
      by (inl e)       = cong (watched c q P) (same-place rs rs′ e)
      by (inr (l , r)) = trans (blind c fair q (still-left rs) P (place rs) (is-still-left rs) l) (sym (blind c fair q (still-left rs′) P (place rs′) (is-still-left rs′) r))

    -- Not the same: one plan sees it, and it is the same plan for all places and charges.
    told-apart : (q : Nat) (rs rs′ : List Request) → watched c q (fixed (steps q)) (place rs) ≡ watched c q (fixed (steps q)) (place rs′) → least (still-left rs) (suc q) ≡ least (still-left rs′) (suc q)
    told-apart q rs rs′ e = read-off q (still-left rs) (still-left rs′) (trans (sym (steps-show c fair q (still-left rs) (place rs) (is-still-left rs))) (trans e (steps-show c fair q (still-left rs′) (place rs′) (is-still-left rs′))))

  -- The same for lists of requests whose quotas are at most q together.
  alike-lists : (q : Nat) (rs rs′ : List Request) → least (still-left rs) (suc q) ≡ least (still-left rs′) (suc q) → (qs : List Request) → quotas qs ≤ q → statuses qs (place rs) ≡ statuses qs (place rs′)
  alike-lists q rs rs′ e qs p = trans (sym (as-listed q qs (place rs) p)) (trans (alike by-quota quota-is-fair q rs rs′ e (fixed qs)) (as-listed q qs (place rs′) p))

  told-by-lists : (q : Nat) (rs rs′ : List Request) → ((qs : List Request) → quotas qs ≤ q → statuses qs (place rs) ≡ statuses qs (place rs′)) → least (still-left rs) (suc q) ≡ least (still-left rs′) (suc q)
  told-by-lists q rs rs′ same = told-apart by-quota quota-is-fair q rs rs′
    (trans (as-listed q (steps q) (place rs) fits) (trans (same (steps q) fits) (sym (as-listed q (steps q) (place rs′) fits))))
    where fits = ≤-is (steps-cost q)

  ----------------------------------------------------------------------
  -- One request alone, for as many answers as transitions

  single : (q : Nat) (rs : List Request) → statuses (probe q) (place rs) ≡ left-status (still-left rs - q) ∷ []
  single q rs = cong (_∷ []) (trans (cong (λ r → state-of (snd r)) (to-the-last q q (place rs) (≤-refl q))) (by (compared (still-left rs) q)))
    where
    now = status-of (ticks by-one q (resumed (place rs)))
    by : (still-left rs ≤ q) ⊎ (suc q ≤ still-left rs) → now ≡ left-status (still-left rs - q)
    by (inl p) = trans (over-by (still-left rs) q (resumed (place rs)) (is-still-left rs) p) (cong left-status (sym (nothing-more (still-left rs) q p)))
      where
      nothing-more : (n q : Nat) → n ≤ q → n - q ≡ zero
      nothing-more zero    zero    p = refl
      nothing-more zero    (suc q) p = refl
      nothing-more (suc n) (suc q) p = nothing-more n q p
    by (inr p) = trans (not-over now refl) (cong left-status (sym (something (still-left rs) q p)))
      where
      something : (n q : Nat) → suc q ≤ n → n - q ≡ suc (n - suc q)
      something (suc n) zero    p = refl
      something (suc n) (suc q) p = something n q p
      not-over : (st : Status) → now ≡ st → now ≡ cut
      not-over cut       e = e
      not-over exhausted e = ⊥-elim (one-too-many q (≤-trans (suc q) (still-left rs) q p (by-then (still-left rs) q (resumed (place rs)) (is-still-left rs) e)))
