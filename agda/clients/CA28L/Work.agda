{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, the cost: after CA26S's first search, whose tests CA26S.Work counts, one answer
-- takes at most 32 operations, whatever the numbers are. One operation is one +, -, *,
-- comparison or test for 0, as in CA13D.Cost, whose record and notation are used.
module CA28L.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic
open import CA13D.Cost using (Ticked; _after_; ticks; return; tick; _>>=_) renaming (result to outcome)
open import CA13D.Draws using (sign)
open import CA26S.Line using (Found; none; found)
open import CA28L.Least

private
  -- One point and its price
  costᵗ : (b c x y k j i : Nat) → Ticked Nat
  costᵗ b c x y k j i = do
    k′ ← tick (1 + k)
    p ← tick (i * k′)
    u ← tick (x - p)
    j′ ← tick (1 + j)
    q ← tick (i * j′)
    v ← tick (y + q)
    f ← tick (b - u)
    s ← tick (sign u)
    r ← tick (f + s)
    f′ ← tick (c - v)
    s′ ← tick (sign v)
    r′ ← tick (f′ + s′)
    tick (r + r′)

  by-endsᵗ : (p : Nat → Ticked Nat) (n i : Nat) → Ticked Nat
  by-endsᵗ p n zero          = do u ← p 0 ; v ← p n ; d ← tick (u ≤ᵇ v) ; return (choose d u v)
  by-endsᵗ p n (suc zero)    = do u ← p 0 ; v ← p n ; d ← tick (u ≤ᵇ v) ; return (choose d v u)
  by-endsᵗ p n (suc (suc i)) = p 1

module _ (e m b c : Nat) where

  leastᵗ : Found → Nat → Ticked (Maybe Nat)
  leastᵗ line              zero    = return (just 0)
  leastᵗ none              (suc i) = return nothing
  leastᵗ (found x y k j n) (suc i) = do
    d ← tick (i ≤ᵇ n)
    choose d
      (do e′ ← tick (1 + e)
          w  ← tick (e′ ≤ᵇ m)
          f  ← choose w (costᵗ b c x y k j i) (do
                 m′ ← tick (1 + m)
                 w′ ← tick (m′ ≤ᵇ e)
                 choose w′ (do q ← tick (n - i) ; costᵗ b c x y k j q) (by-endsᵗ (costᵗ b c x y k j) n i))
          return (just f))
      (return nothing)

  private
    choice : {A : Set} (d : Bool) (m n : Ticked A) → outcome (choose d m n) ≡ choose d (outcome m) (outcome n)
    choice true  m n = refl
    choice false m n = refl

    most : {A : Set} (d : Bool) (m n : Ticked A) (k : Nat) → ticks m ≤ k → ticks n ≤ k → ticks (choose d m n) ≤ k
    most true  m n k p q = p
    most false m n k p q = q

    by-ends-same : (x y k j n i : Nat) → outcome (by-endsᵗ (costᵗ b c x y k j) n i) ≡ by-ends (cost e m b c x y k j) n i
    by-ends-same x y k j n zero          = refl
    by-ends-same x y k j n (suc zero)    = refl
    by-ends-same x y k j n (suc (suc i)) = refl

    by-ends-cost : (x y k j n i : Nat) → ticks (by-endsᵗ (costᵗ b c x y k j) n i) ≤ 27
    by-ends-cost x y k j n zero          = tt
    by-ends-cost x y k j n (suc zero)    = tt
    by-ends-cost x y k j n (suc (suc i)) = tt

  -- It is the same answer
  least-same : (l : Found) (k : Nat) → outcome (leastᵗ l k) ≡ least e m b c l k
  least-same l                 zero    = refl
  least-same none              (suc i) = refl
  least-same (found x y k j n) (suc i) = trans (choice (i ≤ᵇ n) _ _) (cong (λ f → choose (i ≤ᵇ n) (just f) nothing)
    (trans (choice (suc e ≤ᵇ m) _ _) (cong (choose (suc e ≤ᵇ m) (cost e m b c x y k j i)) (trans (choice (suc m ≤ᵇ e) _ _) (cong (choose (suc m ≤ᵇ e) (cost e m b c x y k j (n - i))) (by-ends-same x y k j n i))))))

  least-cost : (l : Found) (k : Nat) → ticks (leastᵗ l k) ≤ 32
  least-cost l                 zero    = tt
  least-cost none              (suc i) = tt
  least-cost (found x y k j n) (suc i) = most (i ≤ᵇ n) _ _ 31 (subst (_≤ 29) (sym (+-zero (ticks chosen)))
    (most (suc e ≤ᵇ m) _ _ 29 tt (most (suc m ≤ᵇ e) _ _ 27 tt (by-ends-cost x y k j n i)))) tt
    where
    chosen : Ticked Nat
    chosen = choose (suc e ≤ᵇ m) (costᵗ b c x y k j i) (do
      m′ ← tick (1 + m)
      w′ ← tick (m′ ≤ᵇ e)
      choose w′ (do q ← tick (n - i) ; costᵗ b c x y k j q) (by-endsᵗ (costᵗ b c x y k j) n i))
