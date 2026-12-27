{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28S, a side that is probed too little. On it there are n changes, and each request
-- shows one of them at most. Then a caller with fewer than n probes of that side misses a
-- change, however often it probes the other side. CA25K.Blind has this for both sides
-- together.
module CA28S.Unseen where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA11J.Rounds using (Request)
open import CA19J.Runs using (≤-trans; +-suc)
open import CA25K.Probing
open import CA25K.Costs using (number-on)

private variable
  O R : Set

private
  -- 1 if the two numbers are the same.
  same : Nat → Nat → Nat
  same zero    zero    = 1
  same zero    (suc j) = 0
  same (suc i) zero    = 0
  same (suc i) (suc j) = same i j

  same-self : (i : Nat) → same i i ≡ 1
  same-self zero    = refl
  same-self (suc i) = same-self i

  at : Nat → Maybe Nat → Nat
  at i nothing  = 0
  at i (just j) = same i j

  sum : Nat → (Nat → Nat) → Nat
  sum zero    f = 0
  sum (suc n) f = f n + sum n f

  sum-0 : (n : Nat) (f : Nat → Nat) → ((i : Nat) → suc i ≤ n → f i ≡ 0) → sum n f ≡ 0
  sum-0 zero    f z = refl
  sum-0 (suc n) f z = trans (cong (_+ sum n f) (z n (≤-refl n))) (sum-0 n f λ i l → z i (≤-suc (suc i) n l))

  exchange : (a b c e : Nat) → (a + b) + (c + e) ≡ (a + c) + (b + e)
  exchange zero    zero    c e = refl
  exchange zero    (suc b) c e = trans (cong suc (exchange zero b c e)) (sym (+-suc c (b + e)))
  exchange (suc a) b       c e = cong suc (exchange a b c e)

  sum-of-both : (n : Nat) (f g : Nat → Nat) → sum n (λ i → f i + g i) ≡ sum n f + sum n g
  sum-of-both zero    f g = refl
  sum-of-both (suc n) f g = trans (cong ((f n + g n) +_) (sum-of-both n f g)) (exchange (f n) (g n) (sum n f) (sum n g))

  other-number : (i j : Nat) → suc i ≤ j → same i j ≡ 0
  other-number zero    (suc j) l = refl
  other-number (suc i) (suc j) l = other-number i j l

  compare : (n j : Nat) → (suc n ≤ j) ⊎ ((n ≡ j) ⊎ (suc j ≤ n))
  compare zero    zero    = inr (inl refl)
  compare zero    (suc j) = inl tt
  compare (suc n) zero    = inr (inr tt)
  compare (suc n) (suc j) with compare n j
  ... | inl l       = inl l
  ... | inr (inl e) = inr (inl (cong suc e))
  ... | inr (inr l) = inr (inr l)

  other-number′ : (i j : Nat) → suc j ≤ i → same i j ≡ 0
  other-number′ (suc i) zero    l = refl
  other-number′ (suc i) (suc j) l = other-number′ i j l

  sum-same : (n j : Nat) → sum n (λ i → same i j) ≤ 1
  sum-same zero    j = tt
  sum-same (suc n) j with compare n j
  ... | inl l          = subst (_≤ 1) (sym (cong (_+ sum n (λ i → same i j)) (other-number n j l))) (sum-same n j)
  ... | inr (inl refl) = subst (_≤ 1) (sym (trans (cong (_+ sum n (λ i → same i n)) (same-self n)) (cong suc (sum-0 n _ λ i l → other-number i n l)))) tt
  ... | inr (inr l)    = subst (_≤ 1) (sym (cong (_+ sum n (λ i → same i j)) (other-number′ n j l))) (sum-same n j)

  sum-at : (n : Nat) (m : Maybe Nat) → sum n (λ i → at i m) ≤ 1
  sum-at n nothing  = subst (_≤ 1) (sym (sum-0 n _ λ i l → refl)) tt
  sum-at n (just j) = sum-same n j

  -- One of them is 0, or their sum is n at least.
  zero-or-large : (n : Nat) (f : Nat → Nat) → (Σ Nat λ i → (suc i ≤ n) × (f i ≡ 0)) ⊎ (n ≤ sum n f)
  zero-or-large zero    f = inr tt
  zero-or-large (suc n) f with zero-or-large n f
  ... | inl (i , (l , e)) = inl (i , (≤-suc (suc i) n l , e))
  ... | inr l             = by (f n) refl
    where
    by : (m : Nat) → f n ≡ m → (Σ Nat λ i → (suc i ≤ suc n) × (f i ≡ 0)) ⊎ (suc n ≤ f n + sum n f)
    by zero    e = inl (n , (≤-refl n , e))
    by (suc m) e = inr (subst (λ a → suc n ≤ a + sum n f) (sym e) (up m n (sum n f) l))
      where
      up : (m a b : Nat) → a ≤ b → a ≤ m + b
      up zero    a b l = l
      up (suc m) a b l = ≤-suc a (m + b) (up m a b l)

  plus-one : (a b c : Nat) → a ≤ 1 → b ≤ c → a + b ≤ suc c
  plus-one zero       b c p q = ≤-suc b c q
  plus-one (suc zero) b c p q = q

  no-part : (a b : Nat) → a + b ≡ 0 → (a ≡ 0) × (b ≡ 0)
  no-part zero b e = refl , e

module _ (hit : Request → Maybe Nat) where

  private
    -- How often the change i is shown on side s.
    shown-to : Side → Nat → List (Side × Request) → Nat
    shown-to s     i []                 = 0
    shown-to one   i ((one , r) ∷ rs)   = at i (hit r) + shown-to one i rs
    shown-to one   i ((other , r) ∷ rs) = shown-to one i rs
    shown-to other i ((one , r) ∷ rs)   = shown-to other i rs
    shown-to other i ((other , r) ∷ rs) = at i (hit r) + shown-to other i rs

    one-more : (n : Nat) (m : Maybe Nat) (f : Nat → Nat) (c : Nat) → sum n f ≤ c → sum n (λ i → at i m + f i) ≤ suc c
    one-more n m f c l = subst (_≤ suc c) (sym (sum-of-both n (λ i → at i m) f)) (plus-one (sum n λ i → at i m) (sum n f) c (sum-at n m) l)

    in-all : (n : Nat) (s : Side) (rs : List (Side × Request)) → sum n (λ i → shown-to s i rs) ≤ number-on s rs
    in-all n s     []                 = subst (_≤ 0) (sym (sum-0 n _ λ i l → refl)) tt
    in-all n one   ((one , r) ∷ rs)   = one-more n (hit r) (λ i → shown-to one i rs) _ (in-all n one rs)
    in-all n one   ((other , r) ∷ rs) = in-all n one rs
    in-all n other ((one , r) ∷ rs)   = in-all n other rs
    in-all n other ((other , r) ∷ rs) = one-more n (hit r) (λ i → shown-to other i rs) _ (in-all n other rs)

    not-hit : (r : Request) {i : Nat} → at i (hit r) ≡ 0 → hit r ≡ just i → ⊥
    not-hit r {i} z e = one≢0 (trans (sym (trans (cong (at i) e) (same-self i))) z)
      where
      one≢0 : 1 ≡ 0 → ⊥
      one≢0 ()

  -- `see′` is `see` with the change i on side s.
  record Changed (s : Side) (i : Nat) (see see′ : Views O) : Set where
    field
      here      : (r : Request) → (hit r ≡ just i → ⊥) → see′ s r ≡ see s r
      elsewhere : (s′ : Side) → (s′ ≡ s → ⊥) → (r : Request) → see′ s′ r ≡ see s′ r

  module _ {s : Side} {i : Nat} {see see′ : Views O} (c : Changed s i see see′) where

    open Changed c

    -- All replies are the same, and so are all later requests.
    unnoticed : (P : Caller O R) → shown-to s i (asked see P) ≡ 0 → (asked see′ P ≡ asked see P) × (result see′ P ≡ result see P)
    unnoticed (done r) z = refl , refl
    unnoticed (probe s′ r next) z = by (reply-is s′ s here elsewhere z)
      where
      reply-is : (s′ s : Side) → ((r : Request) → (hit r ≡ just i → ⊥) → see′ s r ≡ see s r) → ((s′ : Side) → (s′ ≡ s → ⊥) → (r : Request) → see′ s′ r ≡ see s′ r)
               → shown-to s i ((s′ , r) ∷ asked see (next (see s′ r))) ≡ 0 → (see′ s′ r ≡ see s′ r) × (shown-to s i (asked see (next (see s′ r))) ≡ 0)
      reply-is one   one   e o z = e r (not-hit r (fst (no-part (at i (hit r)) _ z))) , snd (no-part (at i (hit r)) _ z)
      reply-is one   other e o z = o one (λ ()) r , z
      reply-is other one   e o z = o other (λ ()) r , z
      reply-is other other e o z = e r (not-hit r (fst (no-part (at i (hit r)) _ z))) , snd (no-part (at i (hit r)) _ z)
      by : (see′ s′ r ≡ see s′ r) × (shown-to s i (asked see (next (see s′ r))) ≡ 0)
         → ((s′ , r) ∷ asked see′ (next (see′ s′ r)) ≡ (s′ , r) ∷ asked see (next (see s′ r))) × (result see′ (next (see′ s′ r)) ≡ result see (next (see s′ r)))
      by (e , z′) = trans (cong (λ o → (s′ , r) ∷ asked see′ (next o)) e) (cong ((s′ , r) ∷_) (fst rest)) , trans (cong (λ o → result see′ (next o)) e) (snd rest)
        where rest = unnoticed (next (see s′ r)) z′

  -- Fewer than n probes of side s, and some change below n leaves all of a run as it is.
  misses-here : (n : Nat) (s : Side) (see : Views O) (P : Caller O R)
              → (Σ Nat λ i → (suc i ≤ n) × ((see′ : Views O) → Changed s i see see′ → (asked see′ P ≡ asked see P) × (result see′ P ≡ result see P)))
              ⊎ (n ≤ number-on s (asked see P))
  misses-here n s see P with zero-or-large n (λ i → shown-to s i (asked see P))
  ... | inl (i , (l , z)) = inl (i , (l , λ see′ c → unnoticed c P z))
  ... | inr l             = inr (≤-trans n _ _ l (in-all n s (asked see P)))
