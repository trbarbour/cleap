{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A, beside the brief's class: is there ANY single guard for a condition, also one that the
-- request doesn't write as an exclusion? If a guard at (u , v) works with names for some condition M, then
-- it works with names for "H, or the pair (u , v)". So one try for each pair decides it.
-- This only decides. No client runs it, since a plan of CA35B wants a request for the names.
module CA36A.Wider where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA35B.Depths using (not; and-left; and-right)
open import CA35B.Language

-- The pair (u , v), and H with it
pair-at : (u v : Nat) → Condition
pair-at u v x y = (x == u) && (y == v)

or-pair : (u v : Nat) → Condition → Condition
or-pair u v H x y = H x y || pair-at u v x y

-- A guard at (u , v) with names f and d for some M, for all pairs that the search meets
Guarded-by : Condition → (b u v : Nat) → Set
Guarded-by H b u v = Σ Condition λ M → (Σ (Nat → Maybe Bool) λ f → Σ (Nat → Maybe Bool) λ d → Fits M b f d)
                   × ((x y : Nat) → x ≤ b → y ≤ x → (M x y && not (pair-at u v x y)) ≡ H x y)

record Single (H : Condition) (b : Nat) : Set where
  constructor single-guard
  field
    u v      : Nat
    in-range : (u ≤ b) × (v ≤ u)
    unwanted : H u v ≡ false
    others   : Named (or-pair u v H) b
open Single public

private
  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal zero    (suc n) ()
  equal (suc m) zero    ()
  equal (suc m) (suc n) e = cong suc (equal m n e)

  is-pair : (u v x y : Nat) → pair-at u v x y ≡ true → (x ≡ u) × (y ≡ v)
  is-pair u v x y e = equal x u (and-left (x == u) _ e) , equal y v (and-right (x == u) _ e)

  absurd : {A : Set} → true ≡ false → A
  absurd ()

-- What is found is a guard.
sound : (H : Condition) (b : Nat) (g : Single H b) → Guarded-by H b (u g) (v g)
sound H b (single-guard u v _ un n) = or-pair u v H , (about-x (list n) b , about-y (list n) , exact n) , λ x y _ _ → by x y (H x y) refl (pair-at u v x y) refl
  where
  by : (x y : Nat) (h : Bool) → H x y ≡ h → (p : Bool) → pair-at u v x y ≡ p → ((h || p) && not p) ≡ h
  by x y true  e true  q = let d , c = is-pair u v x y q in absurd (trans (sym e) (trans (cong (λ x → H x y) d) (trans (cong (H u) c) un)))
  by x y true  e false q = refl
  by x y false e true  q = refl
  by x y false e false q = refl

-- And if nothing is found, no pair (u , v) and no M work.
private
  Fails : Condition → (b u v : Nat) → Set
  Fails H b u v = H u v ≡ false → No-names (or-pair u v H) b

  try-pair : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → Single H b ⊎ Fails H b u v
  try-pair H b u v u≤ v≤ = by (H u v) refl
    where
    named-or : H u v ≡ false → Named (or-pair u v H) b ⊎ No-names (or-pair u v H) b → Single H b ⊎ Fails H b u v
    named-or e (inl n) = inl (single-guard u v (u≤ , v≤) e n)
    named-or e (inr k) = inr λ _ → k
    by : (h : Bool) → H u v ≡ h → Single H b ⊎ Fails H b u v
    by true  e = inr λ d → absurd (trans (sym e) d)
    by false e = named-or e (names? (or-pair u v H) b)

  -- Either something is found below m, or P holds for all numbers up to m.
  up-to : {A : Set} {P : Nat → Set} (m : Nat) → ((i : Nat) → i ≤ m → A ⊎ P i) → A ⊎ ((i : Nat) → i ≤ m → P i)
  up-to zero    h = by (h 0 tt)
    where
    by : _ ⊎ _ → _ ⊎ ((i : Nat) → i ≤ 0 → _)
    by (inl a) = inl a
    by (inr p) = inr λ { zero _ → p ; (suc i) k → ⊥-elim k }
  up-to {A} {P} (suc m) h = by (h 0 tt) (up-to m λ i i≤ → h (suc i) i≤)
    where
    by : A ⊎ P 0 → A ⊎ ((i : Nat) → i ≤ m → P (suc i)) → A ⊎ ((i : Nat) → i ≤ suc m → P i)
    by (inl a) _       = inl a
    by (inr p) (inl a) = inl a
    by (inr p) (inr q) = inr λ { zero _ → p ; (suc i) i≤ → q i i≤ }

  None : Condition → Nat → Set
  None H b = (u : Nat) → u ≤ b → (v : Nat) → v ≤ u → Fails H b u v

  complete : (H : Condition) (b : Nat) → No-names H b → None H b → (u v : Nat) → Guarded-by H b u v → ⊥
  complete H b un none u v (M , (f , d , fit) , e) = by (inside u b) (inside v u)
    where
    inside : (m n : Nat) → (m ≤ n) ⊎ (m ≤ n → ⊥)
    inside zero    n       = inl tt
    inside (suc m) zero    = inr λ h → h
    inside (suc m) (suc n) = inside m n
    -- Where the pair is out of range, or M leaves it out, M is H.
    alike : ((x y : Nat) → x ≤ b → y ≤ x → pair-at u v x y ≡ true → M x y ≡ false) → ⊥
    alike h = un f d λ x y x≤ y≤ → trans (fit x y x≤ y≤) (trans (at (M x y) (pair-at u v x y) (h x y x≤ y≤)) (e x y x≤ y≤))
      where
      at : (m p : Bool) → (p ≡ true → m ≡ false) → m ≡ (m && not p)
      at true  true  h = h refl
      at true  false h = refl
      at false p     h = refl
    outside : ((u ≤ b) → (v ≤ u) → ⊥) → ⊥
    outside h = alike λ x y x≤ y≤ q → let i , j = is-pair u v x y q in ⊥-elim (h (subst (_≤ b) i x≤) (subst (λ y → y ≤ u) j (subst (y ≤_) i y≤)))
    by : (u ≤ b) ⊎ (u ≤ b → ⊥) → (v ≤ u) ⊎ (v ≤ u → ⊥) → ⊥
    by (inr n)  _        = outside λ h _ → n h
    by (inl _)  (inr n)  = outside λ _ h → n h
    by (inl u≤) (inl v≤) = on (M u v) refl
      where
      sure : (n : Nat) → (n == n) ≡ true
      sure zero    = refl
      sure (suc n) = sure n
      there : pair-at u v u v ≡ true
      there = trans (cong (_&& (v == v)) (sure u)) (sure v)
      gone : (m p : Bool) → p ≡ true → (m && not p) ≡ false
      gone true  _ refl = refl
      gone false _ refl = refl
      on : (m : Bool) → M u v ≡ m → ⊥
      on false q = alike λ x y _ _ k → let i , j = is-pair u v x y k in trans (cong (λ x → M x y) i) (trans (cong (M u) j) q)
      on true  q = none u u≤ v v≤ (trans (sym (e u v u≤ v≤)) (gone (M u v) (pair-at u v u v) there)) f d λ x y x≤ y≤ →
        trans (fit x y x≤ y≤) (trans (as x y (M x y) (pair-at u v x y) refl refl) (cong (_|| pair-at u v x y) (e x y x≤ y≤)))
        where
        as : (x y : Nat) (m p : Bool) → M x y ≡ m → pair-at u v x y ≡ p → m ≡ ((m && not p) || p)
        as x y true  true  _ _ = refl
        as x y true  false _ _ = refl
        as x y false false _ _ = refl
        as x y false true  a k = let i , j = is-pair u v x y k in sym (trans (sym (trans (cong (λ x → M x y) i) (trans (cong (M u) j) q))) a)

-- Names, one guard, or proof that neither is possible
decide : (H : Condition) (b : Nat) → Named H b ⊎ Single H b ⊎ (No-names H b × ((u v : Nat) → Guarded-by H b u v → ⊥))
decide H b = by (names? H b)
  where
  found : No-names H b → Single H b ⊎ None H b → Named H b ⊎ Single H b ⊎ (No-names H b × ((u v : Nat) → Guarded-by H b u v → ⊥))
  found un (inl g)    = inr (inl g)
  found un (inr none) = inr (inr (un , complete H b un none))
  by : Named H b ⊎ No-names H b → _
  by (inl n)  = inl n
  by (inr un) = found un (up-to b λ u u≤ → up-to u λ v v≤ → try-pair H b u v u≤ v≤)
