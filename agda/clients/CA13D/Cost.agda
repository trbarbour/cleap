{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the cost model: the same procedure, written so that it counts its operations. One
-- operation is one +, -, *, quotient, comparison or test for 0 on the machine's naturals, whatever
-- their size. Choosing a branch and building the span are free.
module CA13D.Cost where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign)
open import CA13D.Threshold

record Ticked (A : Set) : Set where
  constructor _after_
  field
    result : A
    ticks : Nat
open Ticked public

return : {A : Set} → A → Ticked A
return a = a after 0

tick : {A : Set} → A → Ticked A
tick a = a after 1

infixl 1 _>>=_
_>>=_ : {A B : Set} → Ticked A → (A → Ticked B) → Ticked B
m >>= k = result (k (result m)) after (ticks m + ticks (k (result m)))

-- m is the worth less 1, and s = t + fuel and w = b + c are given.
passesᵗ : (m t s w first y : Nat) → Ticked Bool
passesᵗ m t s w first y = do
  enough ← tick (first ≤ᵇ y)
  choose enough
    (do worth  ← tick (y * suc m)
        x      ← tick (t - worth)
        share  ← tick (y * m)
        signx  ← tick (sign x)
        signy  ← tick (sign y)
        signs  ← tick (signx + signy)
        own    ← tick (share + signs)
        price  ← tick (w + own)
        tick (price ≤ᵇ s))
    (return false)

attemptᵗ : (Nat → Ticked Bool) → Nat → Nat → Ticked Span → Ticked Span
attemptᵗ good first y other = do
  yes ← good y
  choose yes
    (do missing ← tick (last-first y)
        n       ← tick (1 + missing)
        return (span first y n))
    other
  where
  last-first : Nat → Nat
  last-first y = y - first

affordableᵗ : (p t b c fuel : Nat) → Ticked Span
affordableᵗ p t b c fuel = do
  m      ← tick (1 + p)
  s      ← tick (t + fuel)
  w      ← tick (b + c)
  need   ← tick (t - b)
  raised ← tick (need + m)
  first  ← tick (quotient raised m)
  held   ← tick (quotient t m)
  fewer  ← tick (c ≤ᵇ held)
  let most = choose fewer c held
  left   ← tick (s - w)
  bought ← tick (quotient left p)
  lower  ← tick (most ≤ᵇ bought)
  let r = choose lower most bought
      good = passesᵗ m t s w first
  attemptᵗ good first r (do
    r′ ← tick (r - 1)
    attemptᵗ good first r′ (do
      r″ ← tick (r′ - 1)
      attemptᵗ good first r″ (return none)))

------------------------------------------------------------------------
-- It is the same procedure

private
  choice : {A : Set} (d : Bool) (m n : Ticked A) → result (choose d m n) ≡ choose d (result m) (result n)
  choice true  m n = refl
  choice false m n = refl

  same-pass : (m t b c fuel y : Nat) → result (passesᵗ m t (t + fuel) (b + c) (lowest m t b) y) ≡ passes m t b c fuel y
  same-pass m t b c fuel y = by (lowest m t b ≤ᵇ y)
    where
    rest-of : Ticked Bool
    rest-of = (due m t b c y ≤ᵇ (t + fuel)) after 9
    by : (d : Bool) → result (choose d rest-of (return false)) ≡ (d && (due m t b c y ≤ᵇ (t + fuel)))
    by true  = refl
    by false = refl

  same-attempt : (goodᵗ : Nat → Ticked Bool) (good : Nat → Bool) (first y : Nat) (oᵗ : Ticked Span) (o : Span)
               → result (goodᵗ y) ≡ good y → result oᵗ ≡ o → result (attemptᵗ goodᵗ first y oᵗ) ≡ attempt good first y o
  same-attempt goodᵗ good first y oᵗ o e d = trans (choice (result (goodᵗ y)) _ oᵗ)
    (trans (cong (λ g → choose g (upto first y) (result oᵗ)) e) (cong (choose (good y) (upto first y)) d))

same : (p t b c fuel : Nat) → result (affordableᵗ p t b c fuel) ≡ affordable p t b c fuel
same p t b c fuel =
  same-attempt goodᵗ good first r _ _ (pass r) (same-attempt goodᵗ good first (r - 1) _ _ (pass (r - 1)) (same-attempt goodᵗ good first (r - 1 - 1) _ _ (pass (r - 1 - 1)) refl))
  where
  first = lowest (suc p) t b
  r     = reach p t b c fuel
  good  = passes (suc p) t b c fuel
  goodᵗ = passesᵗ (suc p) t (t + fuel) (b + c) first
  pass  = same-pass (suc p) t b c fuel

------------------------------------------------------------------------
-- 45 operations at most, whatever the numbers are

private
  pass-cost : (m t s w first y : Nat) → ticks (passesᵗ m t s w first y) ≤ 10
  pass-cost m t s w first y = by (first ≤ᵇ y)
    where
    by : (d : Bool) → 1 + ticks (choose d ((((w + (y * m + (sign (t - y * suc m) + sign y))) ≤ᵇ s)) after 9) (return false)) ≤ 10
    by true  = tt
    by false = tt

  attempt-cost : (good : Nat → Ticked Bool) (first y n : Nat) (o : Ticked Span) → ticks (good y) ≤ 10 → 2 ≤ n → ticks o ≤ n
               → ticks (attemptᵗ good first y o) ≤ 10 + n
  attempt-cost good first y n o g l h = +-mono (ticks (good y)) 10 _ n g (by (result (good y)))
    where
    by : (d : Bool) → ticks (choose d (upto first y after 2) o) ≤ n
    by true  = l
    by false = h

cost : (p t b c fuel : Nat) → ticks (affordableᵗ p t b c fuel) ≤ 45
cost p t b c fuel = attempt-cost good first r 24 _ (pass r) tt (attempt-cost good first (r - 1) 13 _ (pass (r - 1)) tt
    (attempt-cost good first (r - 1 - 1) 2 (return none) (pass (r - 1 - 1)) tt tt))
  where
  first = lowest (suc p) t b
  r     = reach p t b c fuel
  good  = passesᵗ (suc p) t (t + fuel) (b + c) first
  pass  = pass-cost (suc p) t (t + fuel) (b + c) first
