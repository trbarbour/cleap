{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, what probes cost in transitions, with replays counted on their own. A snapshot
-- is the place of a stored number T. To get there takes T transitions.
--
--   `made-on`     the transitions of all probes of one side from a snapshot that is kept;
--   `reopened-on` the same if each probe begins with the number again;
--   `with-replays`  the difference is just T for each probe;
--   `made-few`    a probe makes at most its quota;
--   `pages-each`, `firsts-each`   how many probes of each side the two callers make.
module CA25K.Costs where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Dec; yes; no; Discrete)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_*_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (≤-trans)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Right

private variable
  A : Set

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  -- a + (b + c) with a and b exchanged.
  front : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  front zero    b c = refl
  front (suc a) b c = trans (cong suc (front a b c)) (sym (+-suc b (a + c)))

  +-mono : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  +-mono zero    zero    c d p q = q
  +-mono zero    (suc b) c d p q = ≤-suc c (b + d) (+-mono zero b c d tt q)
  +-mono (suc a) (suc b) c d p q = +-mono a b c d p q

  half-is : (a b : Nat) → a + a ≡ b + b → a ≡ b
  half-is zero    zero    e = refl
  half-is zero    (suc b) ()
  half-is (suc a) zero    ()
  half-is (suc a) (suc b) e = cong suc (half-is a b (cong (λ { zero → zero ; (suc n) → n }) (trans (sym (+-suc a a)) (trans (cong (λ { zero → zero ; (suc n) → n }) e) (+-suc b b)))))

-- How many probes there are of a side.
number-on : Side → List (Side × Request) → Nat
number-on s     []                 = 0
number-on one   ((one , _) ∷ rs)   = suc (number-on one rs)
number-on one   ((other , _) ∷ rs) = number-on one rs
number-on other ((one , _) ∷ rs)   = number-on other rs
number-on other ((other , _) ∷ rs) = suc (number-on other rs)

module _ (h : Keeping) (x : SessionIn h A) where

  cost-of : Request → Nat
  cost-of r = Reply.cost (look-counted h r x)

  cost-few : (k w : Nat) → cost-of (k answers-within w) ≤ w
  cost-few k w = subst (_≤ w) (sym (cong Reply.cost (look-counted-is h w k w x (≤-refl w)))) (few k w (notes h w x))
    where
    few : (k w : Nat) (t : Trace A) → made (read k w t) ≤ w
    few zero    w       t            = tt
    few (suc k) zero    t            = tt
    few (suc k) (suc w) ended        = tt
    few (suc k) (suc w) going        = tt
    few (suc k) (suc w) (silent t)   = few (suc k) w t
    few (suc k) (suc w) (yields _ t) = few k w t

  made-on : Side → List (Side × Request) → Nat
  made-on s     []                 = 0
  made-on one   ((one , r) ∷ rs)   = cost-of r + made-on one rs
  made-on one   ((other , _) ∷ rs) = made-on one rs
  made-on other ((one , _) ∷ rs)   = made-on other rs
  made-on other ((other , r) ∷ rs) = cost-of r + made-on other rs

  reopened-on : (T : Nat) → Side → List (Side × Request) → Nat
  reopened-on T s     []                 = 0
  reopened-on T one   ((one , r) ∷ rs)   = (T + cost-of r) + reopened-on T one rs
  reopened-on T one   ((other , _) ∷ rs) = reopened-on T one rs
  reopened-on T other ((one , _) ∷ rs)   = reopened-on T other rs
  reopened-on T other ((other , r) ∷ rs) = (T + cost-of r) + reopened-on T other rs

  with-replays : (T : Nat) (s : Side) (rs : List (Side × Request)) → reopened-on T s rs ≡ number-on s rs * T + made-on s rs
  with-replays T s     []                 = refl
  with-replays T one   ((one , r) ∷ rs)   = one-more-probe T (cost-of r) (number-on one rs * T) (made-on one rs) (with-replays T one rs)
    where
    one-more-probe : (T c a m : Nat) {b : Nat} → b ≡ a + m → (T + c) + b ≡ (T + a) + (c + m)
    one-more-probe T c a m refl = trans (assoc T c (a + m)) (trans (cong (T +_) (front c a m)) (sym (assoc T a (c + m))))
  with-replays T one   ((other , _) ∷ rs) = with-replays T one rs
  with-replays T other ((one , _) ∷ rs)   = with-replays T other rs
  with-replays T other ((other , r) ∷ rs) = one-more-probe T (cost-of r) (number-on other rs * T) (made-on other rs) (with-replays T other rs)
    where
    one-more-probe : (T c a m : Nat) {b : Nat} → b ≡ a + m → (T + c) + b ≡ (T + a) + (c + m)
    one-more-probe T c a m refl = trans (assoc T c (a + m)) (trans (cong (T +_) (front c a m)) (sym (assoc T a (c + m))))

  made-few : (d : Discrete A) (q : Nat) (s : Side) (rs : List (Side × Request)) → Within d q rs → made-on s rs ≤ number-on s rs * q
  made-few d q s     []                                  l       = tt
  made-few d q one   ((one , (k answers-within w)) ∷ rs)   (l , m) = +-mono (cost-of (k answers-within w)) q _ _ (≤-trans (cost-of (k answers-within w)) w q (cost-few k w) l) (made-few d q one rs m)
  made-few d q one   ((other , (_ answers-within _)) ∷ rs) (l , m) = made-few d q one rs m
  made-few d q other ((one , (_ answers-within _)) ∷ rs)   (l , m) = made-few d q other rs m
  made-few d q other ((other , (k answers-within w)) ∷ rs) (l , m) = +-mono (cost-of (k answers-within w)) q _ _ (≤-trans (cost-of (k answers-within w)) w q (cost-few k w) l) (made-few d q other rs m)

------------------------------------------------------------------------
-- Both callers probe the two sides in turn

private
  Even : List (Side × Request) → Set
  Even rs = number-on one rs ≡ number-on other rs

  both-sides : (rs : List (Side × Request)) → number-on one rs + number-on other rs ≡ length rs
  both-sides []                 = refl
  both-sides ((one , _) ∷ rs)   = cong suc (both-sides rs)
  both-sides ((other , _) ∷ rs) = trans (+-suc (number-on one rs) (number-on other rs)) (cong suc (both-sides rs))

  each-side : (rs : List (Side × Request)) → Even rs → (p : Nat) → length rs ≡ p + p → (s : Side) → number-on s rs ≡ p
  each-side rs e p l one   = half-is (number-on one rs) p (trans (cong (number-on one rs +_) e) (trans (both-sides rs) l))
  each-side rs e p l other = trans (sym e) (each-side rs e p l one)

module _ (d : Discrete A) where

  private
    pages-even : (see : Views (Shown A)) (n b : Nat) → Even (asked see (pages d n b))
    pages-even see zero    b = refl
    pages-even see (suc n) b = cong suc (by (shown-same d (see one (b answers-within b)) (see other (b answers-within b))))
      where
      by : {P : Set} (D : Dec P) → Even (asked see (pages-if d n b D))
      by (yes _) = pages-even see n (suc b)
      by (no _)  = refl

    firsts-even : (see : Views (Reply A)) (n k q : Nat) → Even (asked see (firsts d n k q))
    firsts-even see zero    k q = refl
    firsts-even see (suc n) k q = cong suc (by (reply-same d (see one (k answers-within q)) (see other (k answers-within q))))
      where
      on : (b : Bool) → Even (asked see (firsts-on d n k q b))
      on true  = refl
      on false = firsts-even see n (suc k) q
      by : {P : Set} (D : Dec P) → Even (asked see (firsts-if d n k q (see one (k answers-within q)) (see other (k answers-within q)) D))
      by (yes _) = on (fewer d k (Reply.answers (see one (k answers-within q))))
      by (no _)  = refl

  module _ (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) (q : Nat) where

    private
      few : (rs : List (Side × Request)) → Even rs → (m : Nat) → (Σ Nat λ p → (length rs ≡ p + p) × (p ≤ m)) → (s : Side) → number-on s rs ≤ m
      few rs e m (p , (l , r)) s = subst (_≤ m) (sym (each-side rs e p l s)) r

    pages-each : (s : Side) → number-on s (asked (views h h′ x y) (by-pages d q)) ≤ suc q
    pages-each = few _ (pages-even (views h h′ x y) (suc q) 0) (suc q) (pages-few d h h′ x y q)

    firsts-each : (s : Side) → number-on s (asked (views-counted h h′ x y) (by-answers d q)) ≤ suc (how-many d (notes h q x))
    firsts-each = few _ (firsts-even (views-counted h h′ x y) (suc q) 1 q) _ (answers-few d h h′ x y q)
