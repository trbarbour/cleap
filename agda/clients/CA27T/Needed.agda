{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, a bound from below for any caller, with no session yet. There are candidates
-- 0, 1, ..., m. Each request splits them at a place of its own: it has one reply for those
-- before it and one for the others. A caller that tells n candidates apart then has one on
-- which it makes d requests with n ≤ 2^d.
module CA27T.Needed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA13D.Arithmetic using (Means; tested; _≤ᵇ_)
open import CA19J.Runs using (≤-trans; ≤-both; +-suc; +-zero)
open import CA26I.Halving using (2^)

private variable
  O R : Set

-- A caller may choose each request by all replies so far. O is what a reply shows.
data Asker (O R : Set) : Set where
  done : R → Asker O R
  ask  : Request → (O → Asker O R) → Asker O R

returns : (Request → O) → Asker O R → R
returns see (done r)   = r
returns see (ask r next) = returns see (next (see r))

requests : (Request → O) → Asker O R → List Request
requests see (done r)     = []
requests see (ask r next) = r ∷ requests see (next (see r))

-- One value before `place`, and one from there on.
record Split (m : Nat) (f : Nat → O) : Set where
  constructor split
  field
    place  : Nat
    before : O
    after  : O
    is-before : (c : Nat) → c ≤ m → suc c ≤ place → f c ≡ before
    is-after  : (c : Nat) → c ≤ m → place ≤ c → f c ≡ after

below-or : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
below-or a b = by (a ≤ᵇ b) (tested a b)
  where
  by : (t : Bool) → Means a b t → (a ≤ b) ⊎ (suc b ≤ a)
  by true  p = inl p
  by false p = inr p

module _ (m : Nat) (see : Nat → Request → O) (splits : (r : Request) → Split m (λ c → see c r)) where

  -- The candidates lo, lo + 1, ..., lo + n.
  In : (lo n c : Nat) → Set
  In lo n c = (lo ≤ c) × (c ≤ lo + n)

  Apart : (lo n : Nat) → Asker O R → Set
  Apart lo n P = (c c′ : Nat) → In lo n c → In lo n c′ → returns (see c) P ≡ returns (see c′) P → c ≡ c′

  private
    grow : (d : Nat) → 2^ d ≤ 2^ d + 2^ d
    grow d = by (2^ d) (2^ d)
      where
      by : (a b : Nat) → a ≤ a + b
      by zero    b = tt
      by (suc a) b = by a b

    up : (a b : Nat) → a ≤ a + b
    up zero    b = tt
    up (suc a) b = up a b

    -- The part between two numbers.
    difference : (a b : Nat) → a ≤ b → Σ Nat λ n → a + n ≡ b
    difference zero    b       l = b , refl
    difference (suc a) (suc b) l = fst (difference a b l) , cong suc (snd (difference a b l))

    assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    assoc zero    b c = refl
    assoc (suc a) b c = cong suc (assoc a b c)

    never : (n : Nat) → suc n ≤ n → ⊥
    never (suc n) l = never n l

  -- n + 1 candidates that P tells apart.
  needed : (P : Asker O R) (lo n : Nat) → lo + n ≤ m → Apart lo n P
         → Σ Nat λ c → In lo n c × (suc n ≤ 2^ (length (requests (see c) P)))
  needed (done r)     lo zero    l apart = lo , ((≤-refl lo , up lo 0) , tt)
  needed (done r)     lo (suc n) l apart = ⊥-elim (never lo (subst (_≤ lo) e (≤-refl lo)))
    where
    e : lo ≡ suc lo
    e = apart lo (suc lo) (≤-refl lo , up lo (suc n)) (≤-suc lo lo (≤-refl lo) , subst (suc lo ≤_) (sym (+-suc lo n)) (up lo n)) refl
  needed (ask r next) lo n l apart = cases (below-or place lo) (below-or place (lo + n))
    where
    open Split (splits r)

    -- All of a part that lies before the place, or after it, go on with the same caller.
    along : (b : O) (lo′ n′ : Nat) → ((c : Nat) → In lo′ n′ c → In lo n c) → ((c : Nat) → In lo′ n′ c → see c r ≡ b) → lo′ + n′ ≤ m
          → Σ Nat λ c → In lo n c × (suc n′ ≤ 2^ (length (requests (see c) (next (see c r)))))
    along b lo′ n′ inside same l′ = by (needed (next b) lo′ n′ l′ λ c c′ i i′ e → apart c c′ (inside c i) (inside c′ i′)
        (trans (cong (λ o → returns (see c) (next o)) (same c i)) (trans e (sym (cong (λ o → returns (see c′) (next o)) (same c′ i′))))))
      where
      by : (Σ Nat λ c → In lo′ n′ c × (suc n′ ≤ 2^ (length (requests (see c) (next b))))) → Σ Nat λ c → In lo n c × (suc n′ ≤ 2^ (length (requests (see c) (next (see c r)))))
      by (c , (i , q)) = c , (inside c i , subst (λ o → suc n′ ≤ 2^ (length (requests (see c) (next o)))) (sym (same c i)) q)

    once-more : {n′ : Nat} → suc n ≤ suc n′ → (Σ Nat λ c → In lo n c × (suc n′ ≤ 2^ (length (requests (see c) (next (see c r))))))
              → Σ Nat λ c → In lo n c × (suc n ≤ 2^ (suc (length (requests (see c) (next (see c r))))))
    once-more {n′} s (c , (i , q)) = c , (i , ≤-trans (suc n) (suc n′) (2^ d + 2^ d) s (≤-trans (suc n′) (2^ d) (2^ d + 2^ d) q (grow d)))
      where d = length (requests (see c) (next (see c r)))

    twice : (a b : Nat) → suc a ≤ suc b → suc n ≤ suc a + suc b → (Σ Nat λ c → In lo n c × (suc b ≤ 2^ (length (requests (see c) (next (see c r))))))
          → Σ Nat λ c → In lo n c × (suc n ≤ 2^ (suc (length (requests (see c) (next (see c r))))))
    twice a b s all (c , (i , q)) = c , (i , ≤-trans (suc n) (suc a + suc b) (2^ d + 2^ d) all (≤-both (suc a) (2^ d) (suc b) (2^ d) (≤-trans (suc a) (suc b) (2^ d) s q) q))
      where d = length (requests (see c) (next (see c r)))

    cases : (place ≤ lo) ⊎ (suc lo ≤ place) → (place ≤ lo + n) ⊎ (suc (lo + n) ≤ place)
          → Σ Nat λ c → In lo n c × (suc n ≤ 2^ (suc (length (requests (see c) (next (see c r))))))
    cases (inl p) _       = once-more (≤-refl n) (along after lo n (λ c i → i) (λ c i → is-after c (≤-trans c (lo + n) m (snd i) l) (≤-trans place lo c p (fst i))) l)
    cases (inr _) (inr p) = once-more (≤-refl n) (along before lo n (λ c i → i) (λ c i → is-before c (≤-trans c (lo + n) m (snd i) l) (≤-trans (suc c) (suc (lo + n)) place (snd i) p)) l)
    -- The place is lo + (a + 1), and lo + n is b above it.
    cases (inr p) (inl q) = larger (difference (suc lo) place p) (difference place (lo + n) q)
      where
      larger : (Σ Nat λ a → suc lo + a ≡ place) → (Σ Nat λ b → place + b ≡ lo + n) → _
      larger (a , ea) (b , eb) = by (below-or a b)
        where
        all : suc n ≤ suc a + suc b
        all = subst (λ k → suc n ≤ suc k) (sym (trans (+-suc a b) (sym (plus-left lo n (suc (a + b)) (trans (sym eb) (trans (cong (_+ b) (sym ea)) (trans (cong suc (assoc lo a b)) (sym (+-suc lo (a + b)))))))))) (≤-refl n)
          where
          plus-left : (lo x y : Nat) → lo + x ≡ lo + y → x ≡ y
          plus-left zero    x y e = e
          plus-left (suc lo) x y e = plus-left lo x y (cong (λ { zero → zero ; (suc k) → k }) e)
        end : lo + a ≤ lo + n
        end = ≤-trans (lo + a) place (lo + n) (subst (lo + a ≤_) ea (≤-suc (lo + a) (lo + a) (≤-refl (lo + a)))) q
        left-part = along before lo a (λ c i → fst i , ≤-trans c (lo + a) (lo + n) (snd i) end)
          (λ c i → is-before c (≤-trans c (lo + n) m (≤-trans c (lo + a) (lo + n) (snd i) end) l) (subst (suc c ≤_) ea (snd i))) (≤-trans (lo + a) (lo + n) m end l)
        right-part = along after place b (λ c i → ≤-trans lo place c (≤-trans lo (suc lo) place (≤-suc lo lo (≤-refl lo)) p) (fst i) , subst (c ≤_) eb (snd i))
          (λ c i → is-after c (≤-trans c (lo + n) m (subst (c ≤_) eb (snd i)) l) (fst i)) (subst (_≤ m) (sym eb) l)
        swap : suc a + suc b ≡ suc b + suc a
        swap = comm (suc a) (suc b)
          where
          comm : (x y : Nat) → x + y ≡ y + x
          comm zero    y = sym (+-zero y)
          comm (suc x) y = trans (cong suc (comm x y)) (sym (+-suc y x))
        by : (a ≤ b) ⊎ (suc b ≤ a) → _
        by (inl s) = twice a b s all right-part
        by (inr s) = twice b a (≤-trans b (suc b) a (≤-suc b b (≤-refl b)) s) (subst (suc n ≤_) swap all) left-part
