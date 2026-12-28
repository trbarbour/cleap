{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A, nested loops with a limit for questions, and what a walk has to do with them. The
-- search of an `upTo m` asks m times at most: is it m, is it m - 1, and so on, and 0 comes free
-- with 1. So each number has its own count of questions, and fuel is what pays for them. The
-- loops here don't know about fuel left over, choices or a cut. They compare a sum with a limit.
module CA32A.Loops where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (walk; single)
open import CA10F.Exact using (≤-trans)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (downwards; when)

------------------------------------------------------------------------
-- 1. The loops

-- The questions until `upTo m` is v
questions : (m v : Nat) → Nat
questions m zero    = m
questions m (suc v) = m - v

_fits_ : Nat → Nat → Bool
zero  fits f     = true
suc q fits zero  = false
suc q fits suc f = q fits f

-- All pairs that pass the equation, x from b down to 0 and for each of them y from c down to 0
filled : (price : Nat → Nat) (t b c : Nat) → List (Nat × Nat)
filled price t b c = each (downwards b) λ x → each (downwards c) λ y → when (t == (x + price y)) (one (x , y))

-- Those among them whose questions fit into the fuel
filled-in : (price : Nat → Nat) (t b c fuel : Nat) → List (Nat × Nat)
filled-in price t b c fuel = each (downwards b) λ x → each (downwards c) λ y →
  when ((questions b x + questions c y) fits fuel) (when (t == (x + price y)) (one (x , y)))

verdict : Bool → Status
verdict true  = exhausted
verdict false = cut

------------------------------------------------------------------------
-- 2. Lists

private
  appended : {A : Set} {a b c d : List A} → a ≡ b → c ≡ d → (a ++ c) ≡ (b ++ d)
  appended refl refl = refl

each≡ : {A B : Set} (xs : List A) {f g : A → List B} → ((x : A) → f x ≡ g x) → each xs f ≡ each xs g
each≡ []       h = refl
each≡ (x ∷ xs) h = appended (h x) (each≡ xs h)

private
  each-none : {A B : Set} (xs : List A) → each xs (λ _ → []) ≡ ([] {A = B})
  each-none []       = refl
  each-none (x ∷ xs) = each-none xs

  when-each : {A B : Set} (b : Bool) (xs : List A) {f : A → List B} → when b (each xs f) ≡ each xs λ x → when b (f x)
  when-each true  xs = refl
  when-each false xs = sym (each-none xs)

  -- Two limits after each other are one.
  when-when : {A : Set} (q q′ f : Nat) (xs : List A) → when (q fits f) (when (q′ fits (f - q)) xs) ≡ when ((q + q′) fits f) xs
  when-when zero    q′ f       xs = refl
  when-when (suc q) q′ zero    xs = refl
  when-when (suc q) q′ (suc f) xs = when-when q q′ f xs

  -- One number more to begin with is one more question for all others.
  own-question : (m : Nat) → suc m - m ≡ 1
  own-question zero    = refl
  own-question (suc m) = own-question m

  one-more : (v m : Nat) → v ≤ m → suc m - v ≡ suc (m - v)
  one-more zero    m       p = refl
  one-more (suc v) (suc m) p = one-more v m p

  one-less : (v m : Nat) → suc v ≤ m → v ≤ m
  one-less zero    m       p = tt
  one-less (suc v) (suc m) p = one-less v m p

  shifted : {B : Set} (H : Nat → Nat → List B) (v m : Nat) → v ≤ m
          → each (downwards v) (λ x → H (questions (suc m) x) x) ≡ each (downwards v) λ x → H (suc (questions m x)) x
  shifted H zero    m p = refl
  shifted H (suc v) m p = appended (cong (λ q → H q (suc v)) (one-more v m (one-less v m p))) (shifted H v m (one-less v m p))

------------------------------------------------------------------------
-- 3. The answers of a walk, and its status, for every fuel

joined-answers : {A : Set} (o o′ : Outcome A) → answers (join o o′) ≡ (answers o ++ answers o′)
joined-answers (outcome _ _) (outcome _ _) = refl

joined-status : {A : Set} (o o′ : Outcome A) → status (join o o′) ≡ both (status o) (status o′)
joined-status (outcome _ _) (outcome _ _) = refl

walk-answers : {A : Set} (m f : Nat) (K : Nat → Nat → Outcome A)
             → answers (walk f m K) ≡ each (downwards m) λ x → when (questions m x fits f) (answers (K x (f - questions m x)))
walk-answers zero    f       K = sym (nothing-after (answers (K zero f)))
  where
  nothing-after : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  nothing-after []       = refl
  nothing-after (x ∷ xs) = cong (x ∷_) (nothing-after xs)
walk-answers {A} (suc m) f K = trans (stepped f) (cong (λ q → H f q (suc m) ++ each (downwards m) (λ x → H f (questions (suc m) x) x)) (sym (own-question m)))
  where
  H : Nat → Nat → Nat → List A
  H f q x = when (q fits f) (answers (K x (f - q)))
  stepped : (f : Nat) → answers (walk f (suc m) K) ≡ (H f 1 (suc m) ++ each (downwards m) (λ x → H f (questions (suc m) x) x))
  stepped zero    = sym (trans (shifted (H zero) m m (≤-refl m)) (each-none (downwards m)))
  stepped (suc f) = trans (joined-answers (K (suc m) f) (walk f m K)) (cong (answers (K (suc m) f) ++_)
    (trans (walk-answers m f K) (sym (shifted (H (suc f)) m m (≤-refl m)))))

-- Every path of the inner walk asks c questions at most, and one of them does.
walk-status : {A : Set} (m c f : Nat) (K : Nat → Nat → Outcome A) → ((x g : Nat) → status (K x g) ≡ verdict (c fits g))
            → status (walk f m K) ≡ verdict ((m + c) fits f)
walk-status zero    c f       K h = h zero f
walk-status (suc m) c zero    K h = refl
walk-status (suc m) c (suc f) K h = trans (joined-status (K (suc m) f) (walk f m K)) (trans (both≡ (h (suc m) f) (walk-status m c f K h)) (weaker m c f))
  where
  both≡ : {p q r s : Status} → p ≡ q → r ≡ s → both p r ≡ both q s
  both≡ refl refl = refl
  weaker : (m c f : Nat) → both (verdict (c fits f)) (verdict ((m + c) fits f)) ≡ verdict ((m + c) fits f)
  weaker m zero    f       = refl
  weaker m (suc c) zero    = none m
    where
    none : (m : Nat) → cut ≡ verdict ((m + suc c) fits zero)
    none zero    = refl
    none (suc m) = refl
  weaker m (suc c) (suc f) = trans (cong (λ q → both (verdict (c fits f)) (verdict (q fits suc f))) (+-suc m c)) (trans (weaker m c f) (cong (λ q → verdict (q fits suc f)) (sym (+-suc m c))))
    where
    +-suc : (m c : Nat) → (m + suc c) ≡ suc (m + c)
    +-suc zero    c = refl
    +-suc (suc m) c = cong suc (+-suc m c)

private
  tested-answers : {A : Set} (t k : Nat) (a : A) → answers (only-if t k (single a)) ≡ when (t == k) (one a)
  tested-answers zero    zero    a = refl
  tested-answers zero    (suc k) a = refl
  tested-answers (suc t) zero    a = refl
  tested-answers (suc t) (suc k) a = tested-answers t k a

  tested-status : {A : Set} (t k : Nat) (a : A) → status (only-if t k (single a)) ≡ exhausted
  tested-status zero    zero    a = refl
  tested-status zero    (suc k) a = refl
  tested-status (suc t) zero    a = refl
  tested-status (suc t) (suc k) a = tested-status t k a

module _ (price : Nat → Nat) (t b c fuel : Nat) where

  private
    inner : Nat → Nat → Outcome (Nat × Nat)
    inner x f = walk f c λ y _ → only-if t (x + price y) (single (x , y))

    inner-answers : (x f : Nat) → answers (inner x f) ≡ each (downwards c) λ y → when (questions c y fits f) (when (t == (x + price y)) (one (x , y)))
    inner-answers x f = trans (walk-answers c f _) (each≡ (downwards c) λ y → cong (when (questions c y fits f)) (tested-answers t (x + price y) (x , y)))

  loops-answers : answers (walk fuel b inner) ≡ filled-in price t b c fuel
  loops-answers = trans (walk-answers b fuel inner) (each≡ (downwards b) λ x →
    trans (cong (when (questions b x fits fuel)) (inner-answers x (fuel - questions b x)))
    (trans (when-each (questions b x fits fuel) (downwards c)) (each≡ (downwards c) λ y → when-when (questions b x) (questions c y) fuel _)))

  loops-status : status (walk fuel b inner) ≡ verdict ((b + c) fits fuel)
  loops-status = walk-status b c fuel inner λ x f → trans (walk-status c 0 f _ λ y _ → tested-status t (x + price y) (x , y)) (cong (λ q → verdict (q fits f)) (+0 c))
    where
    +0 : (m : Nat) → (m + 0) ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)
