{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: back to the declaration. At every supply the search returns those pairs that `joined`
-- yields, that the answers leave, and whose open questions fit into the fuel.
module CA33Q.Yielded where

open import Agda.Builtin.Nat using (_*_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA32A.Exact using (Fills)
open import CA32A.Loops using (_fits_)
open import CA33A.Meaning using (Yields; joined-yields)
open import CA33B.Draws using (Draw; rest; paths)
open import CA33B.Members using (Left; Found; returned; returns; rest-below)
open import CA33Q.Names
open import CA33Q.Mapped

private
  same-numbers : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-numbers zero    zero    e = refl
  same-numbers (suc m) (suc n) e = cong suc (same-numbers m n e)

  same-number : (n : Nat) → (n == n) ≡ true
  same-number zero    = refl
  same-number (suc n) = same-number n

module _ (l : List Said) (t b c fuel x y : Nat) where

  -- The number x is left for the short pieces after p open questions, and y for the long ones after q.
  Permitted : Set
  Permitted = Σ Nat λ p → Σ Nat λ q → Left (short-left l b) x p × Left (long-left l c) y q × (((p + q) fits fuel) ≡ true)

  private
    below-b : (d : Draw) → rest (names-at [] b c l) (short-at []) b ≡ d → (p : Nat) → Left d x p → x ≤ b
    below-b d e p i = rest-below b (short-at []) (names-at [] b c l) x p (subst (λ d → (x , p) ∈ paths d) (sym e) i)

    below-c : (d : Draw) → rest (names-at [] b c l) (long-at []) c ≡ d → (q : Nat) → Left d y q → y ≤ c
    below-c d e q i = rest-below c (long-at []) (names-at [] b c l) y q (subst (λ d → (y , q) ∈ paths d) (sym e) i)

    short-rest : rest (names-at [] b c l) (short-at []) b ≡ short-left l b
    short-rest = rest-is-left b (short-at []) _ _ (found (short-at []) (long-at []) (draws-apart []) b c l short)

    long-rest : rest (names-at [] b c l) (long-at []) c ≡ long-left l c
    long-rest = rest-is-left c (long-at []) _ _ (found (short-at []) (long-at []) (draws-apart []) b c l long)

  -- About the lists alone. The search comes in below, because `with` would unfold it.
  listed-fills : (x , y) ∈ answers (expected l t b c fuel) → Fills t b c x y × Permitted
  listed-fills i = by (returned (4 *_) t (short-left l b) (long-left l c) fuel x y i)
    where
    by : Found (4 *_) t (short-left l b) (long-left l c) fuel (x , y) → Fills t b c x y × Permitted
    by (p , q , left-x , left-y , fits , equal) = (below-b _ short-rest p left-x , below-c _ long-rest q left-y , sym (same-numbers t (x + 4 * y) equal)) , p , q , left-x , left-y , fits

  filling-is-listed : Fills t b c x y → Permitted → (x , y) ∈ answers (expected l t b c fuel)
  filling-is-listed (_ , _ , e) (p , q , left-x , left-y , fits) = returns (4 *_) t (short-left l b) (long-left l c) fuel x y (p , q , left-x , left-y , fits , equal e)
    where
    equal : (x + 4 * y) ≡ t → (t == (x + 4 * y)) ≡ true
    equal e = subst (λ n → (t == n) ≡ true) (sym e) (same-number t)

private
  there : {o o′ : Outcome (Nat × Nat)} {v : Nat × Nat} → o ≡ o′ → v ∈ answers o → v ∈ answers o′
  there refl i = i

  first-by : {A B C : Set} → A ≅ B → B × C → A × C
  first-by i (b , c) = from i b , c

-- With the declaration in place of the equation, at any supply
module _ (l : List Said) (t b c fuel x y : Nat) (s : Supply) where

  found-is-yielded : (x , y) ∈ answers (search fuel (names-at s b c l) (tree-at s t b c)) → Yields t b c x y × Permitted l t b c fuel x y
  found-is-yielded i = first-by (joined-yields t b c x y) (listed-fills l t b c fuel x y (there (mapped l t b c fuel s) i))

  yielded-is-found : Yields t b c x y → Permitted l t b c fuel x y → (x , y) ∈ answers (search fuel (names-at s b c l) (tree-at s t b c))
  yielded-is-found d p = there (sym (mapped l t b c fuel s)) (filling-is-listed l t b c fuel x y (to (joined-yields t b c x y) d) p)
