{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: two nested loops over what is left of the two draws, with a limit for open
-- questions. They generalise the loops of CA32A, where all questions are open.
module CA33B.Loops where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (single)
open import CA10F.Exact using (≤-trans)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (when)
open import CA32A.Loops using (_fits_; verdict; each≡)
open import CA33B.Draws
open import CA33B.Search using (result-of)

module _ (price : Nat → Nat) (t : Nat) (dx dy : Draw) where

  -- All pairs that are still possible and pass the equation
  pairs : List (Nat × Nat)
  pairs = each (paths dx) λ { (x , _) → each (paths dy) λ { (y , _) → when (t == (x + price y)) (one (x , y)) } }

  -- Those whose open questions fit into the fuel
  pairs-in : (fuel : Nat) → List (Nat × Nat)
  pairs-in fuel = each (paths dx) λ { (x , p) → each (paths dy) λ { (y , q) → when ((p + q) fits fuel) (when (t == (x + price y)) (one (x , y))) } }

-- The most open questions on a path through both draws
longest : Draw → Draw → Nat
longest dx dy = most dx + most dy

------------------------------------------------------------------------
-- 1. The list and the status, for every fuel

private
  each-none : {A B : Set} (xs : List A) → each xs (λ _ → []) ≡ ([] {A = B})
  each-none []       = refl
  each-none (x ∷ xs) = each-none xs

  when-each : {A B : Set} (b : Bool) (xs : List A) {f : A → List B} → when b (each xs f) ≡ each xs λ x → when b (f x)
  when-each true  xs = refl
  when-each false xs = sym (each-none xs)

  when-when : {A : Set} (q q′ f : Nat) (xs : List A) → when (q fits f) (when (q′ fits (f - q)) xs) ≡ when ((q + q′) fits f) xs
  when-when zero    q′ f       xs = refl
  when-when (suc q) q′ zero    xs = refl
  when-when (suc q) q′ (suc f) xs = when-when q q′ f xs

  tested : (t k : Nat) (p : Nat × Nat) → (answers (only-if t k (single p)) ≡ when (t == k) (one p)) × (status (only-if t k (single p)) ≡ exhausted)
  tested zero    zero    p = refl , refl
  tested zero    (suc k) p = refl , refl
  tested (suc t) zero    p = refl , refl
  tested (suc t) (suc k) p = tested t k p

  +0 : (m : Nat) → (m + 0) ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  both-parts : {A : Set} {o : Outcome A} {xs : List A} {s : Status} → answers o ≡ xs → status o ≡ s → o ≡ outcome xs s
  both-parts {o = outcome _ _} refl refl = refl

by-loops : (price : Nat → Nat) (t : Nat) (dx dy : Draw) (fuel : Nat)
         → result-of price t dx dy fuel ≡ outcome (pairs-in price t dx dy fuel) (verdict (longest dx dy fits fuel))
by-loops price t dx dy fuel = both-parts
  (trans (walk-answers dx fuel inner) (each≡ (paths dx) λ { (x , p) →
    trans (cong (when (p fits fuel)) (trans (walk-answers dy (fuel - p) _) (each≡ (paths dy) λ { (y , q) → cong (when (q fits (fuel - p))) (fst (tested t (x + price y) (x , y))) })))
    (trans (when-each (p fits fuel) (paths dy)) (each≡ (paths dy) λ { (y , q) → when-when p q fuel _ })) }))
  (walk-status dx (most dy) fuel inner λ x f → trans (walk-status dy 0 f _ λ y _ → snd (tested t (x + price y) (x , y))) (cong (λ n → verdict (n fits f)) (+0 (most dy))))
  where
  inner : Nat → Nat → Outcome (Nat × Nat)
  inner x f = walk-rest f dy λ y _ → only-if t (x + price y) (single (x , y))

------------------------------------------------------------------------
-- 2. When a search ends

private
  fits-from : (q f : Nat) → q ≤ f → (q fits f) ≡ true
  fits-from zero    f       p = refl
  fits-from (suc q) (suc f) p = fits-from q f p

  fits-to : (q f : Nat) → (q fits f) ≡ true → q ≤ f
  fits-to zero    f       e = tt
  fits-to (suc q) (suc f) e = fits-to q f e

  plus : (k m l n : Nat) → k ≤ m → l ≤ n → (k + l) ≤ (m + n)
  plus zero    zero    l n p q = q
  plus zero    (suc m) l n p q = ≤-suc l (m + n) (plus zero m l n tt q)
  plus (suc k) (suc m) l n p q = plus k m l n p q

  each-on : {A B : Set} (xs : List A) {f g : A → List B} → ((x : A) → x ∈ xs → f x ≡ g x) → each xs f ≡ each xs g
  each-on []       h = refl
  each-on (x ∷ xs) h = appended (h x (inl refl)) (each-on xs λ y m → h y (inr m))
    where
    appended : {A : Set} {a b c d : List A} → a ≡ b → c ≡ d → (a ++ c) ≡ (b ++ d)
    appended refl refl = refl

module _ (price : Nat → Nat) (t : Nat) (dx dy : Draw) (fuel : Nat) where

  -- The longest path is enough for all of them.
  all-in-time : longest dx dy ≤ fuel → pairs-in price t dx dy fuel ≡ pairs price t dx dy
  all-in-time e = each-on (paths dx) λ { (x , p) i → each-on (paths dy) λ { (y , q) j →
    cong (λ b → when b (when (t == (x + price y)) (one (x , y))))
      (fits-from (p + q) fuel (≤-trans (p + q) (longest dx dy) fuel (plus p (most dx) q (most dy) (most-is-most dx x p i) (most-is-most dy y q j)) e)) } }

  ends : longest dx dy ≤ fuel → result-of price t dx dy fuel ≡ outcome (pairs price t dx dy) exhausted
  ends e = trans (by-loops price t dx dy fuel) (trans (cong (λ xs → outcome xs (verdict (longest dx dy fits fuel))) (all-in-time e))
    (cong (λ b → outcome (pairs price t dx dy) (verdict b)) (fits-from (longest dx dy) fuel e)))

  -- And it is needed, whether or not that path has a pair.
  needs-the-longest : Exhausted (status (result-of price t dx dy fuel)) → longest dx dy ≤ fuel
  needs-the-longest e = fits-to (longest dx dy) fuel (yes-then (longest dx dy fits fuel) (subst (λ o → Exhausted (status o)) (by-loops price t dx dy fuel) e))
    where
    yes-then : (b : Bool) → Exhausted (verdict b) → b ≡ true
    yes-then true e = refl
