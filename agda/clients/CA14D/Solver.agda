{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14D, the answer without enumeration. The procedure is a small program over +, - and ≤, so
-- that the number of its operations is a fact about the text that computes it.
module CA14D.Solver where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA11E.Price using (≤-antisym)
open import CA12D.Numbers
open import CA12D.Replay using (positive)
open import CA14D.Model

------------------------------------------------------------------------
-- Programs that calculate and compare

data Operation : Set where
  plus minus : Operation

data Steps (A : Set) : Set where
  give : A → Steps A
  calc : Operation → (m n : Nat) → (Nat → Steps A) → Steps A
  ask  : (m n : Nat) → Steps A → Steps A → Steps A          -- the first one if m ≤ n

perform : Operation → Nat → Nat → Nat
perform plus  m n = m + n
perform minus m n = m - n

if : {A : Set} → Bool → A → A → A
if true  a b = a
if false a b = b

run : {A : Set} → Steps A → A
run (give a)       = a
run (calc o m n k) = run (k (perform o m n))
run (ask m n p q)  = if (leq m n) (run p) (run q)

-- No path has more than n operations, whatever the calculations give.
AtMost : {A : Set} → Nat → Steps A → Set
AtMost n       (give a)       = ⊤
AtMost zero    (calc o a b k) = ⊥
AtMost (suc n) (calc o a b k) = (r : Nat) → AtMost n (k r)
AtMost zero    (ask a b p q)  = ⊥
AtMost (suc n) (ask a b p q)  = AtMost n p × AtMost n q

-- What each path must show for its result, given the answers to the questions on it.
Meets : {A : Set} → (A → Set) → Steps A → Set
Meets P (give a)       = P a
Meets P (calc o m n k) = Meets P (k (perform o m n))
Meets P (ask m n p q)  = (m ≤ n → Meets P p) × (suc n ≤ m → Meets P q)

meets : {A : Set} (P : A → Set) (p : Steps A) → Meets P p → P (run p)
meets P (give a)       h = h
meets P (calc o m n k) h = meets P (k (perform o m n)) h
meets P (ask m n p q)  (yes , no) = by (or-less m n)
  where
  by : (m ≤ n) ⊎ (suc n ≤ m) → P (run (ask m n p q))
  by (inl l) = subst (λ d → P (if d (run p) (run q))) (sym (leq-yes m n l)) (meets P p (yes l))
  by (inr g) = subst (λ d → P (if d (run p) (run q))) (sym (leq-no m n g)) (meets P q (no g))

------------------------------------------------------------------------
-- The answers, as numbers of coins of the second kind

data Answer : Set where
  none : Answer
  one  : (y : Nat) → Answer
  span : (first last : Nat) → Answer      -- both, and all between
  ends : (last : Nat) → Answer            -- 0 and `last`, and nothing between

In : Answer → Nat → Set
In none              y = ⊥
In (one z)           y = z ≡ y
In (span first last) y = (first ≤ y) × (y ≤ last)
In (ends last)       y = (0 ≡ y) ⊎ (last ≡ y)

-- No payment is told twice: a span has two ends at least, and separated ends have something between.
Proper : Answer → Set
Proper none              = ⊤
Proper (one y)           = ⊤
Proper (span first last) = suc first ≤ last
Proper (ends last)       = 2 ≤ last

------------------------------------------------------------------------
-- The procedure. With w = b + c and s = t + fuel, a payment is affordable if w and 1 for each of x and y
-- that isn't 0 are at most s. So only s against w, w + 1 and w + 2 matters.

between : (first last : Nat) → Steps Answer
between first last = ask first last (ask last first (give (one first)) (give (span first last))) (give none)

every : (t b c : Nat) → Steps Answer                -- all payments
every t b c = calc minus t b λ first → ask c t (between first c) (between first t)

cheap : (t b c : Nat) → Steps Answer                -- those in which x or y is 0
cheap t b c = ask t b
  (ask t c (ask t 1 (ask t 0 (give (one 0)) (give (span 0 1))) (give (ends t))) (give (one 0)))
  (ask t c (give (one t)) (give none))

free : (t : Nat) → Steps Answer                     -- the one in which both are
free t = ask t 0 (give (one 0)) (give none)

procedure : (t b c fuel : Nat) → Steps Answer
procedure t b c fuel =
  calc plus b c λ w → calc plus t fuel λ s → calc plus 1 w λ w₁ → calc plus 1 w₁ λ w₂ →
  ask w₂ s (every t b c) (ask w₁ s (cheap t b c) (ask w s (free t) (give none)))

affordable : (t b c fuel : Nat) → Answer
affordable t b c fuel = run (procedure t b c fuel)

counting : Answer → Steps Nat
counting none              = give 0
counting (one _)           = give 1
counting (span first last) = calc minus last first λ n → calc plus 1 n give
counting (ends _)          = give 2

count : Answer → Nat
count a = run (counting a)

-- Ten operations for the answer, and two more for the count, whatever the numbers are.
ten : (t b c fuel : Nat) → AtMost 10 (procedure t b c fuel)
ten t b c fuel w s w₁ w₂ =
  (λ first → ((tt , tt) , tt) , ((tt , tt) , tt)) , ((((tt , tt) , tt) , tt) , (tt , tt)) , ((tt , tt) , tt)

two : (a : Answer) → AtMost 2 (counting a)
two none       = tt
two (one _)    = tt
two (span _ _) = λ _ _ → tt
two (ends _)   = tt

------------------------------------------------------------------------
-- It is right

Affordable : (t b c fuel y : Nat) → Set
Affordable t b c fuel y = Feasible t b c y × (price t b c y ≤ t + fuel)

record Right (t b c fuel : Nat) (a : Answer) : Set where
  constructor right
  field
    sound    : (y : Nat) → In a y → Affordable t b c fuel y
    complete : (y : Nat) → Affordable t b c fuel y → In a y
    proper   : Proper a
open Right public

private
  positive≤1 : (n : Nat) → positive n ≤ 1
  positive≤1 zero    = tt
  positive≤1 (suc n) = tt

  raise : (w m n s : Nat) → m ≤ n → n + w ≤ s → w + m ≤ s
  raise w m n s p q = ≤-trans (w + m) (n + w) s (subst (_≤ n + w) (+-comm m w) (+-mono m n w w p (≤-refl w))) q

  -- What a payment may cost beyond w, if s is below w + 1 + n.
  spare : (w m n s : Nat) → suc s ≤ suc n + w → w + m ≤ s → m ≤ n
  spare w m n s p q = cancel w m n (≤-trans (w + m) s (w + n) q (subst (s ≤_) (+-comm n w) p))
    where
    cancel : (w m n : Nat) → w + m ≤ w + n → m ≤ n
    cancel zero    m n p = p
    cancel (suc w) m n p = cancel w m n p

  nil : (n : Nat) → n ≤ 0 → 0 ≡ n
  nil zero _ = refl

  -- Where at most one of x and y isn't 0, the payment is at an end.
  at-end : (t y : Nat) → y ≤ t → positive (t - y) + positive y ≤ 1 → (0 ≡ y) ⊎ (t ≡ y)
  at-end t       zero          p q = inl refl
  at-end (suc t) (suc zero)    p q with t
  ... | zero  = inr refl
  ... | suc _ = ⊥-elim q
  at-end (suc t) (suc (suc y)) p q with at-end t (suc y) p q
  ... | inr e = inr (cong suc e)

  at-both : (t y : Nat) → y ≤ t → positive (t - y) + positive y ≤ 0 → (0 ≡ y) × (t ≡ 0)
  at-both zero    zero    p q = refl , refl
  at-both (suc t) (suc y) p q = ⊥-elim (some (positive (t - y)) q)
    where
    some : (n : Nat) → n + 1 ≤ 0 → ⊥
    some zero    ()
    some (suc n) ()

  zero-feasible : (t b c : Nat) → t ≤ b → Feasible t b c 0
  zero-feasible t b c p = tt , tt , subst (t ≤_) (sym (+-zero b)) p

  all-feasible : (t b c : Nat) → t ≤ c → Feasible t b c t
  all-feasible t b c p = p , ≤-refl t , +-mono 0 b t t tt (≤-refl t)

  zero-cost : (t : Nat) → positive (t - 0) + 0 ≤ 1
  zero-cost t = subst (_≤ 1) (sym (+-zero (positive t))) (positive≤1 t)

  all-cost : (t : Nat) → positive (t - t) + positive t ≤ 1
  all-cost t = subst (λ n → positive n + positive t ≤ 1) (sym (none-left t t (≤-refl t))) (positive≤1 t)

module _ (t b c fuel : Nat) where
  private
    w = b + c
    s = t + fuel
    R = Meets (Right t b c fuel)

    -- All payments, if `last` is the smaller of c and t.
    between-right : (last : Nat) → suc (suc w) ≤ s → ((y : Nat) → y ≤ last → (y ≤ c) × (y ≤ t)) → ((y : Nat) → y ≤ c → y ≤ t → y ≤ last)
                  → R (between (t - b) last)
    between-right last h fits most =
      (λ p →
        (λ q → right (λ y e → inside y (reflexive e) (subst (_≤ last) e p))
                     (λ y a → ≤-antisym (t - b) y (low y a) (≤-trans y last (t - b) (high y a) q)) tt) ,
        (λ q → right (λ y i → inside y (fst i) (snd i)) (λ y a → low y a , high y a) q)) ,
      (λ q → right (λ y ()) (λ y a → not-above last (≤-trans (suc last) (t - b) last q (≤-trans (t - b) y last (low y a) (high y a)))) tt)
      where
      inside : (y : Nat) → t - b ≤ y → y ≤ last → Affordable t b c fuel y
      inside y l u = (fst (fits y u) , snd (fits y u) , minus-bounds t b y l)
        , raise w (positive (t - y) + positive y) 2 s (+-mono (positive (t - y)) 1 (positive y) 1 (positive≤1 (t - y)) (positive≤1 y)) h
      low : (y : Nat) → Affordable t b c fuel y → t - b ≤ y
      low y ((_ , _ , p) , _) = minus-least t b y p
      high : (y : Nat) → Affordable t b c fuel y → y ≤ last
      high y ((p , q , _) , _) = most y p q

    every-right : suc (suc w) ≤ s → R (every t b c)
    every-right h =
      (λ p → between-right c h (λ y u → u , ≤-trans y c t u p) (λ y u _ → u)) ,
      (λ p → between-right t h (λ y u → ≤-trans y t c u (≤-trans t (suc t) c (≤-suc t t (≤-refl t)) p) , u) (λ y _ u → u))

    cheap-right : suc w ≤ s → suc s ≤ suc (suc w) → R (cheap t b c)
    cheap-right h k =
      (λ p →
        (λ q →
          (λ r →
            (λ z → right (λ y e → subst (Affordable t b c fuel) e (at-0 p)) (λ y a → same-0 z y (end y a)) tt) ,
            (λ z → right (λ y i → both-ends p q y (small y (snd i) (≤-antisym t 1 r z))) (λ y a → tt , ≤-trans y t 1 (fst (snd (fst a))) r) tt)) ,
          (λ r → right (both-ends p q) end r)) ,
        (λ q → right (λ y e → subst (Affordable t b c fuel) e (at-0 p))
                     (λ y a → left (λ e → not-above c (≤-trans (suc c) t c q (subst (_≤ c) (sym e) (fst (fst a))))) (end y a)) tt)) ,
      (λ p →
        (λ q → right (λ y e → subst (Affordable t b c fuel) e (at-t q)) (λ y a → last (no-0 p y a) (end y a)) tt) ,
        (λ q → right (λ y ()) (λ y a → not-above c (≤-trans (suc c) t c q (subst (_≤ c) (sym (last (no-0 p y a) (end y a))) (fst (fst a))))) tt))
      where
      at-0 : t ≤ b → Affordable t b c fuel 0
      at-0 p = zero-feasible t b c p , raise w (positive (t - 0) + 0) 1 s (zero-cost t) h
      at-t : t ≤ c → Affordable t b c fuel t
      at-t q = all-feasible t b c q , raise w (positive (t - t) + positive t) 1 s (all-cost t) h
      end : (y : Nat) → Affordable t b c fuel y → (0 ≡ y) ⊎ (t ≡ y)
      end y ((_ , q , _) , a) = at-end t y q (spare w (positive (t - y) + positive y) 1 s k a)
      both-ends : t ≤ b → t ≤ c → (y : Nat) → (0 ≡ y) ⊎ (t ≡ y) → Affordable t b c fuel y
      both-ends p q y (inl e) = subst (Affordable t b c fuel) e (at-0 p)
      both-ends p q y (inr e) = subst (Affordable t b c fuel) e (at-t q)
      same-0 : t ≤ 0 → (y : Nat) → (0 ≡ y) ⊎ (t ≡ y) → 0 ≡ y
      same-0 z y (inl e) = e
      same-0 z y (inr e) = trans (nil t z) e
      small : (y : Nat) → y ≤ 1 → t ≡ 1 → (0 ≡ y) ⊎ (t ≡ y)
      small zero       _ e = inl refl
      small (suc zero) _ e = inr e
      left : {y : Nat} → (t ≡ y → ⊥) → (0 ≡ y) ⊎ (t ≡ y) → 0 ≡ y
      left n (inl e) = e
      left n (inr e) = ⊥-elim (n e)
      last : {y : Nat} → (0 ≡ y → ⊥) → (0 ≡ y) ⊎ (t ≡ y) → t ≡ y
      last n (inl e) = ⊥-elim (n e)
      last n (inr e) = e
      no-0 : suc b ≤ t → (y : Nat) → Affordable t b c fuel y → 0 ≡ y → ⊥
      no-0 p y ((_ , _ , f) , _) e = not-above b (≤-trans (suc b) t b p (subst (t ≤_) (trans (cong (b +_) (sym e)) (+-zero b)) f))

    free-right : w ≤ s → suc s ≤ suc w → R (free t)
    free-right h k =
      (λ z → right (λ y e → subst (Affordable t b c fuel) e (zero-feasible t b c (≤-trans t 0 b z tt)
                     , raise w (positive (t - 0) + 0) 0 s (subst (λ n → positive (n - 0) + 0 ≤ 0) (nil t z) tt) h))
                   (λ y a → fst (both y a)) tt) ,
      (λ z → right (λ y ()) (λ y a → not-above 0 (subst (1 ≤_) (snd (both y a)) z)) tt)
      where
      both : (y : Nat) → Affordable t b c fuel y → (0 ≡ y) × (t ≡ 0)
      both y ((_ , q , _) , a) = at-both t y q (spare w (positive (t - y) + positive y) 0 s k a)

  affordable-right : Right t b c fuel (affordable t b c fuel)
  affordable-right = meets (Right t b c fuel) (procedure t b c fuel)
    (every-right , λ k → (λ h → cheap-right h k) , λ k′ → (λ h → free-right h k′) , λ k″ →
      right (λ y ()) (λ y a → not-above s (≤-trans (suc s) w s k″ (≤-trans w (price t b c y) s
        (subst (_≤ price t b c y) (+-zero w) (+-mono w w 0 (positive (t - y) + positive y) (≤-refl w) tt)) (snd a)))) tt)
