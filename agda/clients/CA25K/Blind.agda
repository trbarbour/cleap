{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, a caller that makes too few probes. On each side there are n variants of one
-- snapshot, and a probe can tell at most one of them from the snapshot itself. Then a
-- caller with fewer than n + n probes misses a variant, whatever it does with the replies.
module CA25K.Blind where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Dec; yes; no)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA11J.Rounds using (Request)
open import CA25K.Probing

private variable
  O R : Set

private
  In : Nat → List Nat → Set
  In i []       = ⊥
  In i (j ∷ js) = (i ≡ j) ⊎ In i js

  -- The list without n.
  without : Nat → List Nat → List Nat
  keep : {P : Set} → Dec P → Nat → List Nat → List Nat
  without n []       = []
  without n (j ∷ js) = keep (counts n j) j (without n js)
  keep (yes _) j js = js
  keep (no _)  j js = j ∷ js

  shorter : (n : Nat) (js : List Nat) → length (without n js) ≤ length js
  shorter n [] = tt
  shorter n (j ∷ js) with counts n j
  ... | yes _ = ≤-suc (length (without n js)) (length js) (shorter n js)
  ... | no _  = shorter n js

  still-in : (n i : Nat) (js : List Nat) → (n ≡ i → ⊥) → In i js → In i (without n js)
  still-in n i (j ∷ js) ne p with counts n j
  still-in n i (j ∷ js) ne (inl e) | yes r = ⊥-elim (ne (trans r (sym e)))
  still-in n i (j ∷ js) ne (inr p) | yes r = still-in n i js ne p
  still-in n i (j ∷ js) ne (inl e) | no _  = inl e
  still-in n i (j ∷ js) ne (inr p) | no _  = inr (still-in n i js ne p)

  -- It is there, or taking it out changes nothing.
  is-there : (n : Nat) (js : List Nat) → (In n js × (suc (length (without n js)) ≤ length js)) ⊎ (In n js → ⊥)
  is-there n [] = inr λ ()
  is-there n (j ∷ js) with counts n j
  ... | yes e = inl (inl e , shorter n js)
  ... | no ne with is-there n js
  ...   | inl (p , l) = inl (inr p , l)
  ...   | inr no-one  = inr λ { (inl e) → ne e ; (inr p) → no-one p }

  ≤-trans′ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans′ zero    b       c       p q = tt
  ≤-trans′ (suc a) (suc b) (suc c) p q = ≤-trans′ a b c p q

  less-not : (i n : Nat) → suc i ≤ n → n ≡ i → ⊥
  less-not zero    (suc n) l e = nope e
    where
    nope : {n : Nat} → suc n ≡ zero → ⊥
    nope ()
  less-not (suc i) (suc n) l e = less-not i n l (cong (λ { zero → zero ; (suc k) → k }) e)

  -- Fewer than n numbers leave out one below n.
  missing : (n : Nat) (js : List Nat) → suc (length js) ≤ n → Σ Nat λ i → (suc i ≤ n) × (In i js → ⊥)
  missing (suc n) js l with is-there n js
  ... | inr no-one  = n , (≤-refl n , no-one)
  ... | inl (_ , m) with missing n (without n js) (≤-trans′ (suc (length (without n js))) (length js) n m l)
  ...   | i , (l′ , no-one) = i , (≤-suc (suc i) n l′ , λ p → no-one (still-in n i js (less-not i n l′) p))

module _ (hit : Request → Maybe Nat) where

  private
    add-hit : Maybe Nat → List Nat → List Nat
    add-hit nothing  is = is
    add-hit (just i) is = i ∷ is

    hits : Side → List (Side × Request) → List Nat
    hits s     []               = []
    hits one   ((one , r) ∷ rs)   = add-hit (hit r) (hits one rs)
    hits one   ((other , r) ∷ rs) = hits one rs
    hits other ((one , r) ∷ rs)   = hits other rs
    hits other ((other , r) ∷ rs) = add-hit (hit r) (hits other rs)

    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

    add-few : (m : Maybe Nat) (is : List Nat) → length (add-hit m is) ≤ suc (length is)
    add-few nothing  is = ≤-suc (length is) (length is) (≤-refl (length is))
    add-few (just _) is = ≤-refl (length is)

    +-mono : (a b c : Nat) → a ≤ b → a + c ≤ b + c
    +-mono zero    zero    c p = ≤-refl c
    +-mono zero    (suc b) c p = ≤-suc c (b + c) (+-mono zero b c tt)
    +-mono (suc a) (suc b) c p = +-mono a b c p

    +-monoʳ : (a b c : Nat) → a ≤ b → c + a ≤ c + b
    +-monoʳ a b zero    p = p
    +-monoʳ a b (suc c) p = +-monoʳ a b c p

    all-hits : (rs : List (Side × Request)) → length (hits one rs) + length (hits other rs) ≤ length rs
    all-hits [] = tt
    all-hits ((one , r) ∷ rs) = ≤-trans′ (length (add-hit (hit r) (hits one rs)) + b) (suc a + b) (suc (length rs))
      (+-mono (length (add-hit (hit r) (hits one rs))) (suc a) b (add-few (hit r) (hits one rs))) (all-hits rs)
      where
      a = length (hits one rs)
      b = length (hits other rs)
    all-hits ((other , r) ∷ rs) = ≤-trans′ (a + length (add-hit (hit r) (hits other rs))) (a + suc b) (suc (length rs))
      (+-monoʳ (length (add-hit (hit r) (hits other rs))) (suc b) a (add-few (hit r) (hits other rs))) (subst (_≤ suc (length rs)) (sym (+-suc a b)) (all-hits rs))
      where
      a = length (hits one rs)
      b = length (hits other rs)

    one-is-short : (a b n : Nat) → suc (a + b) ≤ n + n → (suc a ≤ n) ⊎ (suc b ≤ n)
    one-is-short zero    b       (suc n) l = inl tt
    one-is-short (suc a) zero    (suc n) l = inr tt
    one-is-short (suc a) (suc b) (suc n) l = one-is-short a b n (subst (_≤ n + n) (+-suc a b) (subst (suc (a + suc b) ≤_) (+-suc n n) l))

    -- The variant i is told by none of the probes on side s.
    Unseen : Side → Nat → List (Side × Request) → Set
    Unseen s i rs = In i (hits s rs) → ⊥

    -- One side has a variant that no probe tells.
    unseen : (n : Nat) (rs : List (Side × Request)) → suc (length rs) ≤ n + n → Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × Unseen s i rs
    unseen n rs l with one-is-short (length (hits one rs)) (length (hits other rs)) n (≤-trans′ (suc (length (hits one rs) + length (hits other rs))) (suc (length rs)) (n + n) (all-hits rs) l)
    ... | inl p = one , missing n (hits one rs) p
    ... | inr p = other , missing n (hits other rs) p

    added-in : (r : Request) {i : Nat} (is : List Nat) → In i is → In i (add-hit (hit r) is)
    added-in r is p with hit r
    ... | nothing = p
    ... | just _  = inr p

    hit-in : (r : Request) {i : Nat} (is : List Nat) → hit r ≡ just i → In i (add-hit (hit r) is)
    hit-in r {i} is e = subst (λ m → In i (add-hit m is)) (sym e) (inl refl)

  -- One side replaced.
  instead : Side → (Request → O) → Views O → Views O
  instead one   f see one   = f
  instead one   f see other = see other
  instead other f see one   = see one
  instead other f see other = f

  module _ (n : Nat) (see : Views O) (variant : Side → Nat → Request → O)
           (alike : (s : Side) (i : Nat) → suc i ≤ n → (r : Request) → (hit r ≡ just i → ⊥) → variant s i r ≡ see s r) where

    private
      unnoticed : (s : Side) (i : Nat) → suc i ≤ n → (P : Caller O R) → Unseen s i (asked see P) → result (instead s (variant s i) see) P ≡ result see P
      unnoticed s     i l (done r)             no-one = refl
      unnoticed one   i l (probe one r next)   no-one = trans (cong (λ o → result (instead one (variant one i) see) (next o)) (alike one i l r λ e → no-one (hit-in r _ e)))
        (unnoticed one i l (next (see one r)) λ p → no-one (added-in r _ p))
      unnoticed one   i l (probe other r next) no-one = unnoticed one i l (next (see other r)) no-one
      unnoticed other i l (probe one r next)   no-one = unnoticed other i l (next (see one r)) no-one
      unnoticed other i l (probe other r next) no-one = trans (cong (λ o → result (instead other (variant other i) see) (next o)) (alike other i l r λ e → no-one (hit-in r _ e)))
        (unnoticed other i l (next (see other r)) λ p → no-one (added-in r _ p))

    misses-one : (P : Caller O R) → suc (length (asked see P)) ≤ n + n → Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × (result (instead s (variant s i) see) P ≡ result see P)
    misses-one P l with unseen n (asked see P) l
    ... | s , (i , (l′ , no-one)) = s , (i , (l′ , unnoticed s i l′ P no-one))
